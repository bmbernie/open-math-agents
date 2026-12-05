import Erdos23Certificate89H8CoreBridge
import IndependentFootprintReplay

namespace Erdos23Certificate89H8
open Erdos23Enumeration Finset
open scoped Classical

private def bits (p : ℕ) : ℕ :=
  (univ.filter fun i : Fin 6 => p.testBit i.val).card

private def lowBits (n : ℕ) : ℕ := 2 ^ n - 1

private def feature (p : ℕ) : Option Bool × ℤ :=
  (Erd23Core.cutColor 0x100010117 0 p, Erd23Core.cutCross 6 0x3f 0x100010117 0 p)

private theorem feature_checked :
    ∀ p : Fin 64, feature p.val = feature (lowBits (bits p.val)) := by decide +kernel

private def profileCut :=
  Erd23Core.cutPair 25 (Erd23Core.matrix 6 0) 0x3f 0x100010117 0

private def atSizes (key : TwoOutsideKey) : ℤ :=
  381504331935342000000000000 * profileCut
    ⟨lowBits key.left, lowBits key.right, key.forward, key.backward⟩

def independentPairScore (B : AdjMatrix 8) : ℤ :=
  (6 : ℕ).factorial * ∑ U ∈ edgelessFootprints B 6, atSizes (footprintTwoKey B U)

private def actualRows : List (ℕ × PairScoredRow 25 6 89 89 0) :=
  [(381504331935342000000000000, PairScoredRow.ofCut 0 0x3f 0x100010117 0)]

theorem independentPairScore_eq (B : AdjMatrix 8) :
    Erdos23Certificate89H8Group2.group.evaluate B (degreePrunedRootSource B 6 0) =
      independentPairScore B := by
  change (EvaluatedRootGroup.prunedPair 0 actualRows).evaluate B (degreePrunedRootSource B 6 0) = _
  apply score_pair_edgeless_eq
  intro key hl hr
  have left := feature_checked ⟨key.left, hl⟩
  have right := feature_checked ⟨key.right, hr⟩
  change feature key.left = feature (lowBits (bits key.left)) at left
  change feature key.right = feature (lowBits (bits key.right)) at right
  have lColor := congrArg Prod.fst left
  have rColor := congrArg Prod.fst right
  have lCross := congrArg Prod.snd left
  have rCross := congrArg Prod.snd right
  simp only [feature] at lColor rColor lCross rCross
  simp only [actualRows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have cut_eq :
      (PairScoredRow.ofCut (n := 25) (k := 6) (lo := 89) (hi := 89)
        0 0x3f 0x100010117 0).evaluate key =
        profileCut ⟨key.left, key.right, key.forward, key.backward⟩ := by
    have key_eq : proofKey ⟨key.left, key.right, key.forward, key.backward⟩ = key := by
      cases key
      rfl
    simpa only [profileCut, key_eq] using
      congrFun (core_cutPair (n := 25) (k := 6) (lo := 89) (hi := 89) (word := 0)
        0x3f 0x100010117 0) (⟨key.left, key.right, key.forward, key.backward⟩ : Erd23Core.OutsideKey)
  rw [cut_eq]
  simp only [atSizes, compressTwoKey, profileCut, Erd23Core.cutPair]

  rw [lColor, rColor, lCross, rCross]
  rfl

end Erdos23Certificate89H8


