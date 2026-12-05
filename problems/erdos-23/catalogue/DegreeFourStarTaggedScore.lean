import PinnedStarFootprintTags
import DegreeFourStarGramExec

/-! Replay certificate groups using checked tags for the star-containing subsets. -/

namespace Erdos23Catalogue.DegreeFourStarCoverage

open Erdos23Enumeration

structure TaggedGroup (n h : ℕ) (context : AdjMatrix n → Fin n → Prop) (models : ℕ → List ℕ) where
  source : RootSuppliedGroup n h context
  fits : source.rootOrder < h + 1
  known : source.word ∈ models source.rootOrder
  degreeFour : degree (matrix (source.rootOrder + 1) source.word) 0 = 4
  autos : List (List (Fin (source.rootOrder + 1)))
  correct : autos = pinnedCompactRootLists (matrix (source.rootOrder + 1) source.word)
    (matrix (source.rootOrder + 1) source.word) 0

def checkTags {h : ℕ} (B : AdjMatrix (h + 1)) (models : ℕ → List ℕ)
    (tags : ℕ → List (Erd23Core.RootTag (h + 1))) : Bool :=
  (List.range (h + 1)).all fun k =>
    if (models k).isEmpty then true else
      checkPinnedFootprints B k 0 (tags k) && Erd23Core.checkTagLabels (models k) (tags k)

def checkModels (h : ℕ) (models : ℕ → List ℕ) : Bool :=
  (List.range (h + 1)).all fun k => checkPinnedModelSeparation k (models k)

def TaggedGroup.evaluate {n h : ℕ} {context : AdjMatrix n → Fin n → Prop} {models : ℕ → List ℕ}
    (group : TaggedGroup n h context models) (B : AdjMatrix (h + 1))
    (tags : ℕ → List (Erd23Core.RootTag (h + 1))) : ℤ :=
  group.source.evaluateWith B (Erd23Core.taggedRoots (tags group.source.rootOrder)
    group.source.word group.autos)

theorem TaggedGroup.evaluate_eq {n h : ℕ} {context : AdjMatrix n → Fin n → Prop} {models : ℕ → List ℕ}
    (group : TaggedGroup n h context models) (B : AdjMatrix (h + 1))
    (tags : ℕ → List (Erd23Core.RootTag (h + 1))) (deg : degree B 0 = 4)
    (checkedModels : checkModels h models = true) (checkedTags : checkTags B models tags = true) :
    group.evaluate B tags = evalPreparedRows group.source.rows B := by
  have hg := List.mem_range.mpr group.fits
  have separated := List.all_eq_true.mp checkedModels _ hg
  have valid := List.all_eq_true.mp checkedTags _ hg
  have nonempty : (models group.source.rootOrder).isEmpty = false := by
    cases eq : models group.source.rootOrder with
    | nil => exact False.elim (List.not_mem_nil (eq ▸ group.known))
    | cons => rfl
  rw [if_neg (by simp [nonempty])] at valid
  simp only [Bool.and_eq_true] at valid
  apply group.source.evaluateWith_eq
  exact pinnedTaggedRoots_perm B 0 group.source.word (deg.trans group.degreeFour.symm)
    _ valid.1 group.autos group.correct (pinnedTagModels_separated separated valid.2 group.known)

def evalTaggedGroups {n h : ℕ} {context : AdjMatrix n → Fin n → Prop} {models : ℕ → List ℕ}
    (groups : List (TaggedGroup n h context models)) (B : AdjMatrix (h + 1))
    (tags : ℕ → List (Erd23Core.RootTag (h + 1))) : ℤ :=
  (groups.map fun group => group.evaluate B tags).sum

theorem evalTaggedGroups_flatten {n h : ℕ} {context : AdjMatrix n → Fin n → Prop} {models : ℕ → List ℕ}
    (slices : List (List (TaggedGroup n h context models))) (B : AdjMatrix (h + 1))
    (tags : ℕ → List (Erd23Core.RootTag (h + 1))) :
    evalTaggedGroups slices.flatten B tags = (slices.map fun groups => evalTaggedGroups groups B tags).sum := by
  induction slices with
  | nil => rfl
  | cons head tail ih =>
    simp only [evalTaggedGroups, List.flatten_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]

theorem evalTaggedGroups_eq {n h : ℕ} {context : AdjMatrix n → Fin n → Prop} {models : ℕ → List ℕ}
    (groups : List (TaggedGroup n h context models)) (B : AdjMatrix (h + 1))
    (tags : ℕ → List (Erd23Core.RootTag (h + 1))) (deg : degree B 0 = 4)
    (checkedModels : checkModels h models = true) (checkedTags : checkTags B models tags = true) :
    evalTaggedGroups groups B tags = evalPreparedRows (groups.flatMap (·.source.rows)) B := by
  induction groups with
  | nil => rfl
  | cons group groups ih =>
    change group.evaluate B tags + evalTaggedGroups groups B tags =
      evalPreparedRows (group.source.rows ++ groups.flatMap (·.source.rows)) B
    rw [group.evaluate_eq B tags deg checkedModels checkedTags, ih]
    simp [evalPreparedRows, List.map_append, List.sum_append]

end Erdos23Catalogue.DegreeFourStarCoverage
