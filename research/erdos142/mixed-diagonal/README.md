# Four exact diagonal mixed van der Waerden numbers

Conjecture 4.1 of Maran, Reddy, Sharma and Tripathi predicts `w₂(k;k) = p(p+1)+3` when `p` is an odd prime and `k = p+2` is composite. The four cases below give exact sizes of progression-free subsets in the notation of Erdős problem 142. [Original paper, p. 900](https://web.iitd.ac.in/~atripath/publications/mixed_van_der_Waerden.pdf#page=16)

| Prime p | Progression length k | Mixed number W | Exact extremal size rₖ(W) |
| ---: | ---: | ---: | ---: |
| 13 | 15 | 185 | 170 |
| 19 | 21 | 383 | 362 |
| 23 | 25 | 555 | 530 |
| 31 | 33 | 995 | 962 |

A hole is a point outside the proposed progression-free set. A colouring that avoids monochromatic pairs in its first `k−1` colours has at most `k−1` holes. Conversely, any such set of holes can receive distinct exceptional colours. The remaining colour avoids a progression exactly when the holes hit every positive-step progression of length `k`.

At `W−1`, take 1 and the points `ip+2` for `1 ≤ i ≤ k−2` as holes. This is the construction in the proof of Theorem 2.1 of the paper. The verifier checks its size and tests it against every progression in the interval. At `W`, adding the last point as a hole gives a progression-free subset of size `W−k`.

At `W`, the certificate rules out a hitting set of size at most `k−1`. The Boolean variable for point `x` means that `x` is a hole. Each progression contributes a clause requiring at least one of its points to be a hole. The remaining clauses constrain auxiliary variables that count holes along residue classes. The encoding uses the residue-prefix counters previously applied to Conjecture 4.2 by Deldor14. [Earlier construction](https://github.com/Deldor14/open-math-agents/blob/6d79a1ea97e5a731ed89befca74c158718cfe3af/research/erdos142-parity/prime-cases/verify.py)

To see why an actual hitting set would satisfy these clauses, fix a stride and partition the interval into rows of points in each residue class. In any segment of `s` positions on one row, the disjoint consecutive blocks of length `k` require at least `⌊s/k⌋` holes. Subtracting the minimum counts of the other rows from the total budget gives an upper bound for the count on this row. Subtracting the minimum for the unprocessed suffix gives an upper bound for each prefix. These two bounds determine the thresholds that are constant true or false.

For every other threshold `j`, assign the auxiliary variable its actual truth value “the prefix contains at least `j` holes.” On appending a point the new threshold holds precisely when the previous threshold held, or the new point is a hole and the previous count was at least `j−1`. The four clauses in the generator express that equivalence. The segment clauses enforce the disjoint-block lower bounds above. Every hitting set of the proposed size therefore gives a satisfying assignment. The verified contradiction proves that at least `k` holes are necessary at `W`. Together with the explicit lower construction, this proves each threshold and each extremal cardinality in the table.

## Reproduce the results

Use Python 3.11 or later and Lean 4.33.1. From this directory run the following to verify all four cases, or append a prime such as `13` to verify one.

```sh
python verify.py
```

The script checks the lower construction, verifies two explicit positive controls against every CNF clause, regenerates the upper-bound CNF and checks the SHA-256 hashes. It then replays the archived proof with the Lean standard library's LRAT checker. The verifier can run directly from the archived certificates. CaDiCaL 2.1.2 generated the original proofs with `cadical -q --lrat input.cnf proof.lrat`. [Case hashes](cases.json) · [Lean replay](ReplayLRAT.lean)

## A lower inequality in Conjecture 4.3

Keeping the number of colours fixed at 12 gives the following exact thresholds. The lower witnesses come from Fausto Cariboni's lists. The upper certificates use the elementary disjoint-block argument above with a budget of eleven holes. [Five-term witnesses](https://oeis.org/A003004/a003004.txt) · [Six-term witnesses](https://oeis.org/A003005/a003005.txt)

| Progression length | Mixed number | Extremal size at the threshold | Checked LRAT actions |
| ---: | ---: | ---: | ---: |
| 5 | 40 | 28 | 1,249 |
| 6 | 43 | 31 | 14,751 |

The fixed-colour difference is `43 − 40 = 3`. The first lower inequality in Conjecture 4.3 requires at least `5 − 1 = 4`. This counterexample is independent of the two upper inequalities contradicted by `k = 3, r = 4`. The Lean theorem `forces_iff` identifies the forcing condition for every progression length `k ≥ 2` with `rₖ(N) + c ≤ N` in the official Erdős 142 library. [Lean source](../MixedGapCounterexample.lean) · [Case hashes and exact holes](gaps.json)

Run `python verify.py --gaps` to check both thresholds, or append `5` or `6` to select one.
