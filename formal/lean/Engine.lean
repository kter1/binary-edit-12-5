import Std

namespace Edit12.Engine

structure Row where
  eraseV : Nat
  conflict : Nat
  adj : Nat
deriving Inhabited

abbrev Graph := Array Row
set_option exponentiation.threshold 4096

def every : Nat := 2^4096 - 1
def zeroSide : Nat := 2^2048 - 1

@[inline] def fetch (g : Graph) (i : Nat) : Row := g[i]?.getD ⟨every,0,every⟩

def strip (g : Graph) : Nat → Nat → Nat → Nat
  | 0, p, _ => p
  | f+1, p, q =>
    if q == 0 then p else
    let r := fetch g q.log2
    strip g f (p &&& r.eraseV) (q &&& r.conflict)

def trim (g : Graph) : Nat → Nat → Nat
  | 0,p => p
  | k+1,p => if p == 0 then 0 else trim g k (strip g 2048 p p)

@[inline] def left (g : Graph) (p n m : Nat) :=
  if m == 0 then trim g (n-1) p else trim g (m-1) (p &&& zeroSide)

@[inline] def pivot (p : Nat) := (p ^^^ (p-1)).log2

def loop (g : Graph) (test : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, _, l => l == 0
  | f+1, p, l =>
    if l == 0 then true else
    let i := pivot l
    let r := fetch g i
    test (p &&& r.adj) && loop g test f (p &&& r.eraseV) (l &&& r.eraseV)

def solve (g : Graph) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | n+1, m, p => loop g (solve g n (m-1)) 4096 p (left g p (n+1) m)
end Edit12.Engine
