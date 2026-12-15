import Validate
import Sound

namespace Edit12.Engine
set_option exponentiation.threshold 4096

theorem table_good (hc : coverage = true) (ht : tableOK = true) :
    Good graph word index := by
  unfold tableOK at ht
  obtain ⟨size, rows⟩ := Bool.and_eq_true _ _ |>.mp ht
  have sz : graph.size = 4096 := by simpa using size
  have row : ∀ i : Nat, i < 4096 →
      ((fetch graph i).eraseV = (every ^^^ 2^i) ∧
       (fetch graph i).conflict = (bad i &&& (every ^^^ 2^i))) ∧
       (fetch graph i).adj = (every ^^^ bad i) := by
    intro i hi
    have eq := List.all_eq_true.mp rows i (List.mem_range.mpr hi)
    simpa only [rowOK, Bool.and_eq_true, beq_iff_eq] using eq
  have outside : ∀ i : Nat, ¬ i < 4096 → fetch graph i = ⟨every,0,every⟩ := by
    intro i hi
    have h : graph.size ≤ i := by omega
    simp [fetch, Array.getElem?_eq_none h]
  have full (j : Nat) (hj : j < 4096) : every.testBit j = true := by
    simp only [every,Nat.testBit_two_pow_sub_one,decide_eq_true_eq,hj]
  constructor
  · intro x hx
    have mem : x ∈ allWords 12 [] := by simpa [hx] using enumeration [] x
    have h := List.all_eq_true.mp hc x mem
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true,
      Bool.not_eq_true'] at h
    exact ⟨h.1.1,h.1.2,fun e => h.2.resolve_left (by simp [e])⟩
  · intro i j hj ne
    by_cases hi : i < 4096
    · rw [(row i hi).1.1, Nat.testBit_xor, Nat.testBit_two_pow, full j hj]
      simp [ne]
    · rw [outside i hi]
      exact full j hj
  · intro i j hj compat
    by_cases hi : i < 4096
    · have no : (bad i).testBit j = false := by
        cases h : (bad i).testBit j with
        | false => rfl
        | true => exact (bad_sound h compat).elim
      rw [(row i hi).2, Nat.testBit_xor, full j hj, no]
      rfl
    · rw [outside i hi]
      exact full j hj
  · intro i j _ h
    by_cases hi : i < 4096
    · rw [(row i hi).1.2, Nat.testBit_and, Bool.and_eq_true] at h
      exact bad_sound h.1
    · simp [outside i hi] at h

theorem exact_of_checks (hc : coverage = true) (ht : tableOK = true)
    (results : ∀ i < pieces, chunk i = true) :
    (∃ s : List Word, valid s ∧ s.length = 16) ∧
      ∀ s : List Word, valid s → s.length ≤ 16 := by
  obtain ⟨s, len, nd, sizes, cl⟩ := lower_bound
  exact ⟨⟨s, ⟨nd,sizes,cl⟩, len⟩, upper_of_tree (certify (table_good hc ht) results)⟩

#print axioms table_good
#print axioms exact_of_checks
end Edit12.Engine
