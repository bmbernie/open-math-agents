import DenseEnumeration
import IndependentCoreSlope

/-! Use checked relabelings to order the tail census for the profile search. -/

namespace Erdos23Enumeration.IndependentCoreLayout

open N5Reduction.IndependentCoreSlope

structure TailMove where
  original : ℕ
  ordered : ℕ
  permutation : ℕ

def tailMovesValid (t : ℕ) (positive : 0 < t) (moves : List TailMove) : Bool :=
  moves.all fun m => decide (m.ordered < 2 ^ (t * (t - 1) / 2) ∧
    validPerm t positive m.original m.ordered m.permutation)

theorem tailMovesValid_append (t : ℕ) (positive : 0 < t) (xs ys : List TailMove)
    (hx : tailMovesValid t positive xs = true) (hy : tailMovesValid t positive ys = true) :
    tailMovesValid t positive (xs ++ ys) = true := by
  simp [tailMovesValid, List.all_append, tailMovesValid] at hx hy ⊢
  exact ⟨hx,hy⟩

theorem covers_moved_tails {t : ℕ} (positive : 0 < t) (moves : List TailMove)
    (covered : Covers t 0 (moves.map TailMove.original))
    (valid : tailMovesValid t positive moves = true) :
    Covers t 0 (moves.map TailMove.ordered) := by
  intro A hs hl ht he
  obtain ⟨old, hOld, _, before, orig⟩ := covered A hs hl ht he
  obtain ⟨moved, hmem, rfl⟩ := List.mem_map.mp hOld
  have checked := List.all_eq_true.mp valid moved hmem
  have facts : moved.ordered < 2 ^ (t * (t - 1) / 2) ∧
      validPerm t positive moved.original moved.ordered moved.permutation := of_decide_eq_true checked
  obtain ⟨bound, injective, adj⟩ := facts
  let arrange := decodePerm t positive moved.permutation
  let reorder : Equiv.Perm (Fin t) :=
    Equiv.ofBijective arrange ⟨injective, Finite.injective_iff_surjective.mp injective⟩
  refine ⟨moved.ordered, List.mem_map.mpr ⟨moved,hmem,rfl⟩, bound, reorder.trans before, ?_⟩
  have composition : relabel A (reorder.trans before) = relabel (relabel A before) reorder := rfl
  rw [composition, orig]
  funext i j
  simp only [relabel, reorder]
  exact adj i j

structure SharpTailSeed where
  coreEdges : ℕ
  tailWord : ℕ
  crossEdges : ℕ
  deriving DecidableEq

/-- Construct the seed list using the finite sharp-profile shape constraint. -/
def sharpSeeds (h t : ℕ) (words : List ℕ) : List SharpTailSeed :=
  [26, 27, 28].flatMap fun e => words.filterMap fun w =>
    let K := e - orderedEdges (matrix t w) / 2
    if candidateProfile e h K then some ⟨e, w, K⟩ else none

theorem sharp_seed_mem {h t e word : ℕ} {words : List ℕ} (hw : word ∈ words)
    (candidate : candidateProfile e h (e - orderedEdges (matrix t word) / 2)) :
    ⟨e, word, e - orderedEdges (matrix t word) / 2⟩ ∈ sharpSeeds h t words := by
  unfold sharpSeeds
  apply List.mem_flatMap.mpr
  have he : e = 26 ∨ e = 27 ∨ e = 28 := by
    unfold candidateProfile at candidate
    omega
  refine ⟨e, by simpa using he, List.mem_filterMap.mpr ?_⟩
  exact ⟨word, hw, by simp [candidate]⟩

end Erdos23Enumeration.IndependentCoreLayout
