import CertifiedBlockGroup

/-! Recombine row groups after using distinct arithmetic evaluators. -/

namespace Erdos23Enumeration

open Finset

def EvaluatedRootGroup.append {n h lo hi : ℕ}
    (left right : EvaluatedRootGroup n h lo hi)
    (sameOrder : left.group.rootOrder = right.group.rootOrder)
    (sameWord : left.group.word = right.group.word) : EvaluatedRootGroup n h lo hi := by
  obtain ⟨⟨k, word, leftRows⟩, evalLeft, goodLeft⟩ := left
  obtain ⟨⟨l, w, rightRows⟩, evalRight, goodRight⟩ := right
  change k = l at sameOrder
  change word = w at sameWord
  subst l w
  exact
    { group := ⟨k, word, leftRows ++ rightRows⟩
      evaluate := fun B roots => evalLeft B roots + evalRight B roots
      correct := fun B roots => by
        rw [goodLeft, goodRight]
        simp only [cachedGroupedScoreExec, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero, List.map_append, List.sum_append, sum_add_distrib] }

end Erdos23Enumeration
