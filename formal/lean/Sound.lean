import Jobs
import Geometry

/- Correctness does not depend on a particular vertex order, the precise
   greedy strategy, the amount of fuel or counting how many jobs ran. -/
namespace Edit12.Engine

structure Good (g : Graph) (w : Nat → Word) (rank : Word → Nat) : Prop where
  cover : ∀ x : Word, x.length = 12 →
    rank x < 4096 ∧ w (rank x) = x ∧ (endsZero x = true → rank x < 2048)
  erase : ∀ i j : Nat, j < 4096 → i ≠ j → (fetch g i).eraseV.testBit j = true
  take : ∀ i j : Nat, j < 4096 → compatible (w i) (w j) → (fetch g i).adj.testBit j = true
  clash : ∀ i j : Nat, j < 4096 → (fetch g i).conflict.testBit j = true → ¬compatible (w i) (w j)

def hit (rank : Word → Nat) (p : Nat) (x : Word) := p.testBit (rank x) = true

variable {g : Graph} {w : Nat → Word} {rank : Word → Nat}

theorem hit_and {x : Word} {p q : Nat} :
    hit rank (p &&& q) x ↔ hit rank p x ∧ hit rank q x := by
  simp only [hit, Nat.testBit_and, Bool.and_eq_true]

theorem hit_zero {x : Word} : ¬ hit rank 0 x := by simp [hit]

variable (ok : Good g w rank)
include ok

theorem removed {p i : Nat} {x : Word} (len : x.length = 12) (hp : hit rank p x)
    (hn : ¬ hit rank (p &&& (fetch g i).eraseV) x) : i = rank x := by
  apply Classical.byContradiction
  intro ne
  exact hn (hit_and.mpr ⟨hp, ok.erase i _ (ok.cover x len).1 ne⟩)

theorem lost {x : Word} (len : x.length = 12) {f p q : Nat}
    (hp : hit rank p x) (hn : ¬ hit rank (strip g f p q) x) : hit rank q x := by
  induction f generalizing p q with
  | zero => exact (hn hp).elim
  | succ f ih =>
    rw [strip] at hn
    split at hn
    · exact (hn hp).elim
    · rename_i hq
      by_cases h : hit rank (p &&& (fetch g q.log2).eraseV) x
      · exact (hit_and.mp (ih h hn)).1
      · have e := removed ok len hp h
        unfold hit
        rw [← e]
        exact Nat.testBit_log2 (by simpa using hq)

theorem single_color {x y : Word} (lx : x.length = 12) (ly : y.length = 12)
    (xy : compatible x y) {f p q : Nat}
    (px : hit rank p x) (py : hit rank p y)
    (nx : ¬ hit rank (strip g f p q) x) (ny : ¬ hit rank (strip g f p q) y) :
    False := by
  induction f generalizing p q with
  | zero => exact nx px
  | succ f ih =>
    rw [strip] at nx ny
    by_cases hq : (q == 0) = true
    · rw [if_pos hq] at nx
      exact nx px
    rw [if_neg hq] at nx ny
    obtain ⟨bx, ex, _⟩ := ok.cover x lx
    obtain ⟨by', ey, _⟩ := ok.cover y ly
    by_cases hx : hit rank (p &&& (fetch g q.log2).eraseV) x
    · by_cases hy : hit rank (p &&& (fetch g q.log2).eraseV) y
      · exact ih hx hy nx ny
      have e := removed ok ly py hy
      have b := (hit_and.mp (lost ok lx hx nx)).2
      apply ok.clash q.log2 (rank x) bx b
      rw [e, ey, ex]
      exact fun _ path => xy _ path.symm
    have e := removed ok lx px hx
    by_cases hy : hit rank (p &&& (fetch g q.log2).eraseV) y
    · have b := (hit_and.mp (lost ok ly hy ny)).2
      apply ok.clash q.log2 (rank y) by' b
      rw [e, ex, ey]
      exact xy
    have e' := removed ok ly py hy
    have equal : x = y := by rw [← ex, ← ey, ← e, ← e']
    subst y
    have := xy 0 (.nil x)
    omega

-- All candidate words discarded by k passes can be properly colored with k colors.
def dropped (rank : Word → Nat) (p l : Nat) (x : Word) : Prop :=
  x.length = 12 ∧ hit rank p x ∧ ¬hit rank l x

def painted (P : Word → Prop) (k : Nat) : Prop :=
  ∃ c : Word → Nat, (∀ x, P x → c x < k) ∧
    ∀ x y, P x → P y → compatible x y → c x ≠ c y

theorem trim_sound (k p : Nat) : painted (dropped rank p (trim g k p)) k := by
  classical
  induction k generalizing p with
  | zero =>
    refine ⟨fun _ => 0, ?_, ?_⟩
    · exact fun x h => (h.2.2 h.2.1).elim
    · exact fun x y h => (h.2.2 h.2.1).elim
  | succ k ih =>
    rw [trim]
    split
    · rename_i h
      have e : p = 0 := by simpa using h
      subst p
      refine ⟨fun _ => 0, fun _ _ => Nat.zero_lt_succ _, ?_⟩
      exact fun _ _ hx => (hit_zero hx.2.1).elim
    · let s := strip g 2048 p p
      obtain ⟨c, bound, proper⟩ := ih s
      refine ⟨fun x => if hit rank s x then c x else k, ?_, ?_⟩
      · intro x hx
        dsimp only
        split
        · rename_i hs
          exact Nat.lt_succ_of_lt (bound x ⟨hx.1, hs, hx.2.2⟩)
        · exact Nat.lt_succ_self _
      · intro x y hx hy hxy
        by_cases a : hit rank s x <;> by_cases b : hit rank s y <;>
          simp only [a, b, if_true, if_false]
        · exact proper x y ⟨hx.1,a,hx.2.2⟩ ⟨hy.1,b,hy.2.2⟩ hxy
        · exact Nat.ne_of_lt (bound x ⟨hx.1,a,hx.2.2⟩)
        · exact Ne.symm (Nat.ne_of_lt (bound y ⟨hy.1,b,hy.2.2⟩))
        · exact (single_color ok hx.1 hy.1 hxy hx.2.1 hy.2.1 a b).elim

-- A successful loop excludes every clique, provided the part of P outside
-- the branching mask already has a coloring with too few colors.
theorem loop_sound {test : Nat → Bool} {n m k : Nat}
    (few : k < if m = 0 then n+1 else m)
    (child : ∀ (p : Nat) (P : Word → Prop), test p = true →
      (∀ x, P x → x.length = 12 ∧ hit rank p x) → Refute compatible endsZero P n (m-1))
    {f p l : Nat} (P : Word → Prop) (done : loop g test f p l = true)
    (inside : ∀ x, P x → x.length = 12 ∧ hit rank p x)
    (colors : painted (fun x => P x ∧ (m = 0 ∨ endsZero x = true) ∧ ¬hit rank l x) k) :
    Refute compatible endsZero P (n+1) m := by
  induction f generalizing p l P
  all_goals
    by_cases z : l = 0
    · subst l
      obtain ⟨c, lim, proper⟩ := colors
      refine .color c few (fun x hx a => lim x ⟨hx,a,hit_zero⟩) ?_
      exact fun x y hx hy a b _ h => proper x y ⟨hx,a,hit_zero⟩ ⟨hy,b,hit_zero⟩ h
  · exact (z (by simpa only [loop, beq_iff_eq] using done)).elim
  · rename_i f ih
    simp only [loop, show (l == 0) = false from beq_eq_false_iff_ne.mpr z, Bool.false_eq_true,
      if_false, Bool.and_eq_true] at done
    let i := pivot l
    refine .split (w i) (child _ _ done.1 ?_) (ih _ done.2 ?_ ?_)
    · intro x hx
      obtain ⟨len, a⟩ := inside x hx.1
      obtain ⟨b, e, _⟩ := ok.cover x len
      exact ⟨len, hit_and.mpr ⟨a, ok.take i _ b (by rw [e]; exact hx.2)⟩⟩
    · intro x hx
      obtain ⟨len, a⟩ := inside x hx.1
      obtain ⟨b, e, _⟩ := ok.cover x len
      exact ⟨len, hit_and.mpr ⟨a, ok.erase i _ b (fun eq => hx.2 (by rw [eq,e]))⟩⟩
    · obtain ⟨c, lim, proper⟩ := colors
      have sub : ∀ x : Word, (P x ∧ x ≠ w i) ∧ (m = 0 ∨ endsZero x = true) ∧
          ¬hit rank (l &&& (fetch g i).eraseV) x →
          P x ∧ (m = 0 ∨ endsZero x = true) ∧ ¬hit rank l x := by
        rintro x ⟨⟨hx, ne⟩, a, h⟩
        obtain ⟨b, e, _⟩ := ok.cover x (inside x hx).1
        exact ⟨hx, a, fun hl => h (hit_and.mpr
          ⟨hl, ok.erase i _ b (fun eq => ne (by rw [eq,e]))⟩)⟩
      exact ⟨c, fun x h => lim x (sub x h), fun x y a b => proper x y (sub x a) (sub y b)⟩

theorem solve_sound (n m p : Nat) (P : Word → Prop) (done : solve g n m p = true)
    (inside : ∀ x, P x → x.length = 12 ∧ hit rank p x) :
    Refute compatible endsZero P n m := by
  induction n generalizing m p P with
  | zero => simp [solve] at done
  | succ n ih =>
    rw [solve] at done
    let k := if m = 0 then n else m-1
    let pool := if m = 0 then p else p &&& zeroSide
    have few : k < if m = 0 then n+1 else m := by unfold k; split <;> omega
    refine loop_sound ok few (ih (m-1)) P done inside ?_
    have eq : left g p (n+1) m = trim g k pool := by
      by_cases h : m = 0 <;> simp [left, k, pool, h]
    rw [eq]
    obtain ⟨c, lim, proper⟩ := trim_sound ok k pool
    have sub : ∀ x : Word, P x ∧ (m = 0 ∨ endsZero x = true) ∧ ¬hit rank (trim g k pool) x →
        dropped rank pool (trim g k pool) x := by
      rintro x ⟨hx, a, e⟩
      obtain ⟨len,h⟩ := inside x hx
      refine ⟨len,?_,e⟩
      unfold pool
      split
      · exact h
      · rename_i ne
        refine hit_and.mpr ⟨h, ?_⟩
        have b := (ok.cover x len).2.2 (a.resolve_left ne)
        simpa only [hit, zeroSide, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] using b
    exact ⟨c, fun x h => lim x (sub x h), fun x y a b => proper x y (sub x a) (sub y b)⟩

omit ok in
theorem combine (g : Graph) (test : Nat → Bool) (f p l : Nat)
    (parts : ∀ j < pieces, shardLoop g test j f p l = true) : loop g test f p l = true := by
  have pos : 0 < pieces := by decide
  induction f generalizing p l with
  | zero => simpa only [loop, shardLoop] using parts 0 pos
  | succ f ih =>
    by_cases z : l = 0
    · simp [loop, z]
    simp only [loop, shardLoop, show (l == 0) = false from beq_eq_false_iff_ne.mpr z,
      Bool.false_eq_true, if_false, Bool.and_eq_true] at parts ⊢
    refine ⟨?_, ih _ _ (fun j h => (parts j h).2)⟩
    simpa using (parts (pivot l % pieces) (Nat.mod_lt _ pos)).1

omit ok in
theorem certify (proof : Good graph w rank) (results : ∀ i < pieces, chunk i = true) :
    UpperCertificate := by
  apply solve_sound proof 17 9 every
  · rw [solve]
    exact combine graph (solve graph 16 8) _ _ _ results
  · intro x hx
    exact ⟨hx, by simpa only [hit, every, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
                    using (proof.cover x hx).1⟩

#print axioms certify
end Edit12.Engine
