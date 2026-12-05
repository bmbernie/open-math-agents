
import Erdos23Certificate87To88CoreBridge
import IndependentFootprintReplay

namespace Erdos23Certificate87To88
open Erdos23Enumeration Finset
open scoped Classical

private def coefficients : List (ℕ × ℤ) := [(0x0, 72031), (0x1, 9960), (0x2, 9960), (0x3, -11415), (0x4, 9960), (0x5, -11415), (0x6, -11415), (0x7, -7731), (0x8, 9960), (0x9, -11415), (0xa, -11415), (0xb, -7731), (0xc, -11415), (0xd, -7731), (0xe, -7731), (0xf, 2678), (0x10, 9960), (0x11, -11415), (0x12, -11415), (0x13, -7731), (0x14, -11415), (0x15, -7731), (0x16, -7731), (0x17, 2678), (0x18, -11415), (0x19, -7731), (0x1a, -7731), (0x1b, 2678), (0x1c, -7731), (0x1d, 2678), (0x1e, 2678), (0x1f, -12264), (0x20, 9960), (0x21, -11415), (0x22, -11415), (0x23, -7731), (0x24, -11415), (0x25, -7731), (0x26, -7731), (0x27, 2678), (0x28, -11415), (0x29, -7731), (0x2a, -7731), (0x2b, 2678), (0x2c, -7731), (0x2d, 2678), (0x2e, 2678), (0x2f, -12264), (0x30, -11415), (0x31, -7731), (0x32, -7731), (0x33, 2678), (0x34, -7731), (0x35, 2678), (0x36, 2678), (0x37, -12264), (0x38, -7731), (0x39, 2678), (0x3a, 2678), (0x3b, -12264), (0x3c, 2678), (0x3d, -12264), (0x3e, -12264), (0x3f, -7523)]

private def bits (p : ℕ) : ℕ :=
  (univ.filter fun i : Fin 6 => p.testBit i.val).card

private def representative (b : ℕ) : ℕ := 2 ^ b - 1

private def representativeKey (key : TwoOutsideKey) : Erd23Core.OutsideKey :=
  ⟨representative key.left, representative key.right, key.forward, key.backward⟩

private def coreKey (key : TwoOutsideKey) : Erd23Core.OutsideKey :=
  ⟨key.left, key.right, key.forward, key.backward⟩

private def crossTerm (p : ℕ) : ℤ :=
  ((List.finRange 6).map fun i => if p.testBit i.val then (-1 : ℤ) else 0).sum

private def feature (p : ℕ) : Option Bool × ℤ × ℤ × ℤ :=
  (Erd23Core.cutColor 0x100010117 0 p, Erd23Core.cutCross 6 0x3f 0x100010117 0 p,
    (coefficients.lookup p).getD 0, crossTerm p)

set_option maxHeartbeats 0
set_option maxRecDepth 13000

private theorem feature_checked :
    ∀ p : Fin 64, feature p.val = feature (representative (bits p.val)) := by
  decide +kernel

private def scoreCompressed (key : TwoOutsideKey) : ℤ :=
  (Erdos23Certificate87To88Core.rows7.map fun (w, row) =>
    (w : ℤ) * row (representativeKey key)).sum

private theorem compressed_eq (key : TwoOutsideKey)
    (left : key.left < 64) (right : key.right < 64) :
    (Erdos23Certificate87To88Core.rows7.map fun (w, row) =>
      (w : ℤ) * row (coreKey key)).sum = scoreCompressed (compressTwoKey 6 key) := by
  have hl := feature_checked ⟨key.left, left⟩
  have hr := feature_checked ⟨key.right, right⟩
  change feature key.left = feature (representative (bits key.left)) at hl
  change feature key.right = feature (representative (bits key.right)) at hr
  have color (p : ℕ) (h : feature p = feature (representative (bits p))) :=
    congrArg Prod.fst h
  have cross (p : ℕ) (h : feature p = feature (representative (bits p))) :=
    congrArg (fun a => a.2.1) h
  have coeff (p : ℕ) (h : feature p = feature (representative (bits p))) :=
    congrArg (fun a => a.2.2.1) h
  have edges (p : ℕ) (h : feature p = feature (representative (bits p))) :=
    congrArg (fun a => a.2.2.2) h
  simp only [feature] at color cross coeff edges
  simp only [Erdos23Certificate87To88Core.rows7, scoreCompressed, representativeKey,
    compressTwoKey, List.map_cons, List.map_nil, Erd23Core.cutPair, Erd23Core.momentPair,
    Erd23Core.edgePair, coreKey]
  change _ = _
  rw [color _ hl, color _ hr, cross _ hl, cross _ hr]
  have leftCoeff := coeff _ hl
  have rightCoeff := coeff _ hr
  unfold coefficients at leftCoeff rightCoeff
  rw [leftCoeff, rightCoeff]
  have leftEdges := edges _ hl
  have rightEdges := edges _ hr
  unfold crossTerm at leftEdges rightEdges
  rw [leftEdges, rightEdges]

  rfl

private def semanticRows : List (ℕ × PairScoredRow 25 6 87 88 0) := [
    (767878046000000000000, PairScoredRow.ofCut 0x0 0x3f 0x100010117 0x0),
    (41450398960, PairScoredRow.ofMoment 0x0 [(0x0, 72031), (0x1, 9960), (0x2, 9960), (0x3, -11415), (0x4, 9960), (0x5, -11415), (0x6, -11415), (0x7, -7731), (0x8, 9960), (0x9, -11415), (0xa, -11415), (0xb, -7731), (0xc, -11415), (0xd, -7731), (0xe, -7731), (0xf, 2678), (0x10, 9960), (0x11, -11415), (0x12, -11415), (0x13, -7731), (0x14, -11415), (0x15, -7731), (0x16, -7731), (0x17, 2678), (0x18, -11415), (0x19, -7731), (0x1a, -7731), (0x1b, 2678), (0x1c, -7731), (0x1d, 2678), (0x1e, 2678), (0x1f, -12264), (0x20, 9960), (0x21, -11415), (0x22, -11415), (0x23, -7731), (0x24, -11415), (0x25, -7731), (0x26, -7731), (0x27, 2678), (0x28, -11415), (0x29, -7731), (0x2a, -7731), (0x2b, 2678), (0x2c, -7731), (0x2d, 2678), (0x2e, 2678), (0x2f, -12264), (0x30, -11415), (0x31, -7731), (0x32, -7731), (0x33, 2678), (0x34, -7731), (0x35, 2678), (0x36, 2678), (0x37, -12264), (0x38, -7731), (0x39, 2678), (0x3a, 2678), (0x3b, -12264), (0x3c, 2678), (0x3d, -12264), (0x3e, -12264), (0x3f, -7523)]),
    (12607636200000000000, PairScoredRow.ofUpper 0x0)
  ]

private theorem semanticRowsChecked :
    semanticRows.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) =
      Erdos23Certificate87To88Core.rows7 := by
  simp only [semanticRows, Erdos23Certificate87To88Core.rows7, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair] <;> rfl

def compressedEmptyRootScore (B : AdjMatrix 8) : ℤ :=
  (6 : ℕ).factorial * ∑ U ∈ edgelessFootprints B 6, scoreCompressed (footprintTwoKey B U)

theorem score7_eq_compressed (B : AdjMatrix 8) : score7 B = compressedEmptyRootScore B := by
  change (EvaluatedRootGroup.prunedPair 0 semanticRows).evaluate B (degreePrunedRootSource B 6 0) = _
  apply score_pair_edgeless_eq
  intro key left right
  have test := congrArg (fun xs : List (ℕ × (Erd23Core.OutsideKey → ℤ)) =>
    (xs.map fun (w,f) => (w : ℤ) * f (coreKey key)).sum) semanticRowsChecked
  have key_eq : proofKey (coreKey key) = key := by cases key; rfl
  rw [← compressed_eq key left right, ← test]
  simp only [List.map_map, Function.comp_def, key_eq]

end Erdos23Certificate87To88
