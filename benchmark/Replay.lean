import Std.Tactic.BVDecide.LRAT.Checker
import Std.Tactic.BVDecide.LRAT.Parser

/- Runtime experiment only. This does not prove a theorem about an edit code.
   Input is the restricted DIMACS format produced by branch.py. -/
open Std.Sat Std.Tactic.BVDecide

def readCNF (path : String) : IO (CNF Nat) := do
  let lines ← IO.FS.lines path
  let some header := lines[0]? | throw (IO.userError "no header")
  let ["p", "cnf", n, m] := header.splitOn " " | throw (IO.userError "bad header")
  let some limit := n.toNat? | throw (IO.userError "bad variable count")
  if m.toNat? != some (lines.size - 1) then throw (IO.userError "bad clause count")
  let mut cnf : CNF Nat := .empty
  for line in lines[1:] do
    let "0" :: tokens := (line.splitOn " ").reverse | throw (IO.userError "bad clause")
    let mut clause : CNF.Clause Nat := []
    for token in tokens do
      let some x := token.toInt? | throw (IO.userError "bad literal")
      if x == 0 || x.natAbs > limit then throw (IO.userError "literal out of range")
      clause := (x.natAbs - 1, decide (0 < x)) :: clause
    cnf := cnf.add clause
  return cnf

def main (args : List String) : IO Unit := do
  let [input, trace] := args | throw (IO.userError "expected CNF and LRAT paths")
  let cnf ← readCNF input
  let bytes ← IO.FS.readBinFile trace
  match LRAT.parseLRATProof bytes with
  | .error e => throw (IO.userError e)
  | .ok actions =>
    unless LRAT.check actions cnf do throw (IO.userError "LRAT check failed")
    IO.println s!"PASS runtime LRAT check, {cnf.clauses.size} clauses, {actions.size} actions"
