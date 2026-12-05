import Erdos23Certificate90H8CoreBridge
import IndependentFootprintReplay

namespace Erdos23Certificate90H8
open Erdos23Enumeration Finset
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private def bits (p : ℕ) : ℕ :=
  (univ.filter fun i : Fin 6 => p.testBit i.val).card

private def representative (b : ℕ) : ℕ := 2 ^ b - 1

private def representativeKey (key : TwoOutsideKey) : Erd23Core.OutsideKey :=
  ⟨representative key.left, representative key.right, key.forward, key.backward⟩

private def coreKey (key : TwoOutsideKey) : Erd23Core.OutsideKey :=
  ⟨key.left, key.right, key.forward, key.backward⟩

private def crossTerm (p : ℕ) : ℤ :=
  ((List.finRange 6).map fun i => if p.testBit i.val then (-1 : ℤ) else 0).sum

private def feature (p : ℕ) : Option Bool × ℤ × ℤ :=
  (Erd23Core.cutColor 0xfffffffefffefee8 0 p,
    Erd23Core.cutCross 6 0 0xfffffffefffefee8 0 p, crossTerm p)

private theorem feature_checked :
    ∀ p : Fin 64, feature p.val = feature (representative (bits p.val)) := by
  decide +kernel

private def scoreCompressed (key : TwoOutsideKey) : ℤ :=
  (Erdos23Certificate90H8Core.data6.map fun (w, row) =>
    (w : ℤ) * row (representativeKey key)).sum

private theorem compressed_eq (key : TwoOutsideKey)
    (left : key.left < 64) (right : key.right < 64) :
    (Erdos23Certificate90H8Core.data6.map fun (w, row) =>
      (w : ℤ) * row (coreKey key)).sum = scoreCompressed (compressTwoKey 6 key) := by
  have hl := feature_checked ⟨key.left, left⟩
  have hr := feature_checked ⟨key.right, right⟩
  change feature key.left = feature (representative (bits key.left)) at hl
  change feature key.right = feature (representative (bits key.right)) at hr
  have color (p : ℕ) (h : feature p = feature (representative (bits p))) :=
    congrArg Prod.fst h
  have cross (p : ℕ) (h : feature p = feature (representative (bits p))) :=
    congrArg (fun a => a.2.1) h
  have edges (p : ℕ) (h : feature p = feature (representative (bits p))) :=
    congrArg (fun a => a.2.2) h
  simp only [feature] at color cross edges
  simp only [Erdos23Certificate90H8Core.data6, scoreCompressed, representativeKey,
    compressTwoKey, List.map_cons, List.map_nil, Erd23Core.cutPair, Erd23Core.edgePair, coreKey]
  rw [color _ hl, color _ hr, cross _ hl, cross _ hr]
  have leftEdges := edges _ hl
  have rightEdges := edges _ hr
  unfold crossTerm at leftEdges rightEdges
  rw [leftEdges, rightEdges]
  rfl

def compressedEmptyRootScore (B : AdjMatrix 8) : ℤ :=
  (6 : ℕ).factorial * ∑ U ∈ edgelessFootprints B 6, scoreCompressed (footprintTwoKey B U)

theorem score6_eq_compressed (B : AdjMatrix 8) : rawGroup6 B = compressedEmptyRootScore B := by
  change (EvaluatedRootGroup.prunedPair 0 semanticRows6).evaluate B (degreePrunedRootSource B 6 0) = _
  apply score_pair_edgeless_eq
  intro key left right
  have test := congrArg (fun xs : List (ℕ × (Erd23Core.OutsideKey → ℤ)) =>
    (xs.map fun (w,f) => (w : ℤ) * f (coreKey key)).sum) rowsOK6
  have key_eq : proofKey (coreKey key) = key := by cases key; rfl
  rw [← compressed_eq key left right, ← test]
  simp only [List.map_map, Function.comp_def, key_eq]

end Erdos23Certificate90H8
