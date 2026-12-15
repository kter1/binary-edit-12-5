import AllChunks

namespace Edit12

/-- The maximum size of a code of binary words of length 12 with pairwise
    edit distance at least 5 is 16. No prescribed words or order restrictions. -/
theorem binary_edit_12_5 :
    (∃ s : List Word, valid s ∧ s.length = 16) ∧
      ∀ s : List Word, valid s → s.length ≤ 16 :=
  Engine.exact_of_search Engine.complete_search

#print axioms binary_edit_12_5
end Edit12
