import Std.Tactic.BVDecide.LRAT.Checker
import Std.Tactic.BVDecide.LRAT.Parser

/-! Replay an LRAT proof against its DIMACS input using the Lean standard
library checker. DIMACS variable 1 corresponds to Lean variable 0. -/

open Std.Sat Std.Tactic.BVDecide

private def readCNF (path : System.FilePath) : IO (CNF Nat) := do
  let handle ← IO.FS.Handle.mk path .read
  let mut clauses : Array (CNF.Clause Nat) := #[]
  let mut header : Option (Nat × Nat) := none
  repeat
    let raw ← handle.getLine
    if raw.isEmpty then break
    let line := raw.trimAscii.toString
    if line.isEmpty || line.startsWith "c" then continue
    let parts := (line.splitOn " ").filter (fun t => !t.isEmpty)
    if line.startsWith "p " then
      if header.isSome then throw <| IO.userError "duplicate DIMACS header"
      match parts with
      | ["p", "cnf", nv, nc] =>
        let some n := nv.toNat? | throw <| IO.userError "invalid variable count"
        let some m := nc.toNat? | throw <| IO.userError "invalid clause count"
        header := some (n,m)
      | _ => throw <| IO.userError "invalid DIMACS header"
    else
      let some (nv,_) := header | throw <| IO.userError "clause before header"
      unless parts.getLast? == some "0" do throw <| IO.userError "unterminated clause"
      let mut clause : CNF.Clause Nat := []
      for token in parts.dropLast do
        let some lit := token.toInt? | throw <| IO.userError "non-integer literal"
        if lit == 0 || lit.natAbs > nv then throw <| IO.userError "out-of-range literal"
        clause := (lit.natAbs-1, decide (0 < lit)) :: clause
      clauses := clauses.push clause.reverse
  let some (_,nc) := header | throw <| IO.userError "missing header"
  if nc != clauses.size then throw <| IO.userError "incorrect number of clauses"
  return ⟨clauses⟩

def main (args : List String) : IO UInt32 := do
  let [input, proof] := args | throw <| IO.userError "expected CNF and LRAT paths"
  let formula ← readCNF input
  let trace ← LRAT.loadLRATProof proof
  if LRAT.check trace formula then
    IO.println s!"VERIFIED {formula.clauses.size} clauses and {trace.size} LRAT actions"
    return 0
  else
    IO.eprintln "LRAT proof rejected"
    return 1
