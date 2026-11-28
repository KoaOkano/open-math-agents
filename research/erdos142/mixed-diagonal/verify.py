"""Reproduce the exact mixed van der Waerden cases with the Lean LRAT checker."""
from __future__ import annotations

import argparse
import gzip
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent


def neg(literal):
    return not literal if type(literal) is bool else -literal


class Formula:
    def __init__(self, n, holes=None):
        self.variables = n
        self.clauses = []
        self.values = None if holes is None else [False] + [x in holes for x in range(1, n + 1)]

    def new(self, value):
        self.variables += 1
        if self.values is not None:
            self.values.append(value)
        return self.variables

    def clause(self, *literals):
        if any(value is True for value in literals):
            return
        row = tuple(value for value in literals if type(value) is not bool)
        if self.values is not None and not any(self.values[abs(v)] == (v > 0) for v in row):
            raise ValueError(f"explicit positive control falsifies clause {len(self.clauses) + 1}")
        self.clauses.append(row)

    def write(self, destination):
        with destination.open("w", encoding="ascii", newline="\n") as out:
            out.write(f"p cnf {self.variables} {len(self.clauses)}\n")
            for row in self.clauses:
                out.write(" ".join(map(str, row)) + " 0\n")


def progressions(k, n):
    for step in range(1, (n - 1) // (k - 1) + 1):
        for start in range(1, n - (k - 1) * step + 1):
            yield range(start, start + k * step, step)


def generate(k, n, budget, holes=None):
    formula = Formula(n, holes)
    for progression in progressions(k, n):
        formula.clause(*progression)

    # Within any residue row every disjoint block of k points needs a hole.
    # The progression clauses and counters follow the residue-prefix method
    # used by Deldor14 for the adjacent prime cases of Conjecture 4.2.
    for step in range(1, (n - 1) // (k - 1) + 2):
        rows = [list(range(start, n + 1, step)) for start in range(1, step + 1)]
        minimum = sum(len(row) // k for row in rows)
        if minimum > budget:
            formula.clause()
            return formula
        for row in rows:
            length = len(row)
            cap = budget - minimum + length // k
            if step != 1 and cap >= length:
                continue
            low = [i // k for i in range(length + 1)]
            high = [min(i, cap - (length - i) // k) for i in range(length + 1)]
            if any(hi < lo for lo, hi in zip(low, high)):
                formula.clause()
                return formula
            levels = []
            count = 0
            for i, (lo, hi) in enumerate(zip(low, high)):
                if holes is not None and i:
                    count += row[i-1] in holes
                levels.append({j: formula.new(count >= j) for j in range(lo + 1, hi + 1)})

            def at_least(i, j):
                if j <= low[i]:
                    return True
                if j > high[i]:
                    return False
                return levels[i][j]

            for i, point in enumerate(row, 1):
                for j in range(max(1, low[i-1]), high[i-1] + 3):
                    previous = at_least(i-1, j)
                    one_less = at_least(i-1, j-1)
                    current = at_least(i, j)
                    formula.clause(neg(previous), current)
                    formula.clause(neg(one_less), -point, current)
                    formula.clause(neg(current), previous, point)
                    formula.clause(neg(current), one_less)

            for start in range(length):
                for width in range(k, length-start+1, k):
                    needed = width // k
                    for j in range(low[start], high[start]+1):
                        formula.clause(neg(at_least(start, j)), at_least(start+width, j+needed))
    return formula


def sha256(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def verify(case, work, lean):
    k, n = case["k"], case["threshold"]
    if "p" in case:
        p = case["p"]
        if k != p + 2 or n != p*(p+1) + 3:
            raise ValueError("case parameters disagree")
        colours, name = k, f"p{p}"
        holes = {1} | {i*p+2 for i in range(1, k-1)}
    else:
        colours, name = case["colours"], f"g{k}"
        holes = set(case["holes"])
    if len(holes) != colours-1 or not holes <= set(range(1, n)):
        raise ValueError("invalid lower construction")
    for progression in progressions(k, n-1):
        if holes.isdisjoint(progression):
            raise ValueError(f"lower construction misses {list(progression)}")
    # At the lower endpoint this assignment must satisfy every generated clause,
    # including all auxiliary variables. The same test at n allows one more hole.
    generate(k, n-1, colours-1, holes)
    generate(k, n, colours, holes | {n})

    cnf = work / f"{name}.cnf"
    proof = work / f"{name}.lrat"
    formula = generate(k, n, colours-1)
    formula.write(cnf)
    if formula.variables != case["variables"] or len(formula.clauses) != case["clauses"]:
        raise ValueError("formula dimensions disagree")
    del formula
    if sha256(cnf) != case["cnf_sha256"]:
        raise ValueError("generated CNF hash disagrees")
    with gzip.open(ROOT / f"{name}.lrat.gz", "rb") as compressed, proof.open("wb") as out:
        shutil.copyfileobj(compressed, out)
    if sha256(proof) != case["lrat_sha256"]:
        raise ValueError("decompressed LRAT hash disagrees")
    subprocess.run([lean, "--run", str(ROOT / "ReplayLRAT.lean"), str(cnf), str(proof)], check=True)
    print(f"w2({k};{colours}) = {n}, r_{k}({n}) = {n-colours}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("numbers", type=int, nargs="*", help="diagonal primes, or progression lengths with --gaps")
    parser.add_argument("--gaps", action="store_true", help="verify the two fixed-colour thresholds for Conjecture 4.3")
    parser.add_argument("--lean", default="lean", help="Lean 4.33.1 executable")
    args = parser.parse_args()
    source, key = ("gaps.json", "k") if args.gaps else ("cases.json", "p")
    cases = json.loads((ROOT / source).read_text(encoding="utf-8"))
    available = {c[key] for c in cases}
    requested = set(args.numbers) if args.numbers else available
    if requested - available:
        parser.error("no certificate for one of the requested numbers")
    for case in cases:
        if case[key] in requested:
            with tempfile.TemporaryDirectory() as temp:
                verify(case, Path(temp), args.lean)
