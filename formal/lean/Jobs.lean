import Engine

namespace Edit12.Engine

def hex (s : String) : Nat :=
  s.toList.foldl (fun a b => a*16 + (if b < 'a' then b.toNat-48 else b.toNat-87)) 0

-- Untrusted input. Evidence.lean checks that each excluded pair shares a ball.
def graph : Graph :=
  ((include_str ".." / "data" / "bans.txt").splitOn "\n").foldl (fun g s =>
    if s.isEmpty then g else
    let a := hex s
    let e := every ^^^ (1 <<< g.size)
    g.push ⟨e, a &&& e, every ^^^ a⟩) (#[] : Graph)

def pieces : Nat := 256

def shardLoop (g : Graph) (test : Nat → Bool) (tag : Nat) : Nat → Nat → Nat → Bool
  | 0, _, l => l == 0
  | f+1, p, l =>
    if l == 0 then true else
    let i := pivot l
    let r := fetch g i
    ((i % pieces != tag) || test (p &&& r.adj)) &&
      shardLoop g test tag f (p &&& r.eraseV) (l &&& r.eraseV)

def chunk (tag : Nat) : Bool :=
  shardLoop graph (solve graph 16 8) tag 4096 every (left graph every 17 9)

end Edit12.Engine
