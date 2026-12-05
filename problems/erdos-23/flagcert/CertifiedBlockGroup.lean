import SparseGramTable
import BlockCodeBounds

namespace Erdos23Enumeration

structure EvaluatedRootGroup (n h lo hi : ℕ) where
  group : RootedRowGroup n h lo hi
  evaluate (B : AdjMatrix h) : RootSource B group.rootOrder group.word → ℤ
  correct (B : AdjMatrix h) (roots : RootSource B group.rootOrder group.word) :
    evaluate B roots = cachedGroupedScoreExec B [⟨group, roots⟩]

def EvaluatedRootGroup.plain {n h lo hi : ℕ} (group : RootedRowGroup n h lo hi) :
    EvaluatedRootGroup n h lo hi :=
  ⟨group, fun B roots => cachedGroupedScoreExec B [⟨group, roots⟩], fun _ _ => rfl⟩

def EvaluatedRootGroup.block {n h lo hi k r d : ℕ} [NeZero d] (word : ℕ)
    (fit : k + 2 * r ≤ h) (bound : FlagCodeBound k r d) (rows : MomentBlockRows)
    (T : SparseMomentTable) (covers : ∀ row ∈ rows, ∀ entry ∈ row.2, entry.1 ∈ T.codes)
    (verified : T.insideOK rows d = true) : EvaluatedRootGroup n h lo hi where
  group := ⟨k, word, momentBlockRows fit word rows⟩
  evaluate B roots := momentBlockExec n B roots bound (T.coefficient (d := d))
  correct B roots := by
    rw [T.checkInside rows covers verified]
    exact momentBlockExec_eq B roots fit bound rows

abbrev EvaluatedRootCache (B : AdjMatrix h) (n lo hi : ℕ) :=
  Σ g : EvaluatedRootGroup n h lo hi, RootSource B g.group.rootOrder g.group.word

def evaluateWithCache {n h lo hi : ℕ} (B : AdjMatrix h)
    (groups : List (EvaluatedRootCache B n lo hi)) : ℤ :=
  (groups.map fun ⟨g, roots⟩ => g.evaluate B roots).sum

theorem evaluateWithCache_eq {n h lo hi : ℕ} (B : AdjMatrix h)
    (groups : List (EvaluatedRootCache B n lo hi)) : evaluateWithCache B groups =
      cachedGroupedScoreExec B (groups.map fun ⟨g, roots⟩ => ⟨g.group, roots⟩) := by
  induction groups with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨g, roots⟩ := p
    simp only [evaluateWithCache, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, g.correct]
    simp only [cachedGroupedScoreExec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

end Erdos23Enumeration
