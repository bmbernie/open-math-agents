import Erdos23Certificate103R1H8CoreBridge
import MarkedFootprintReplay

namespace Erdos23Certificate103R1H8

open Erdos23Enumeration Finset

private def color (size : ℕ) (marked : Bool) : Bool :=
  decide (marked.toNat + 2 ≤ size)

private def size (profile : ℕ) : ℕ :=
  ((univ : Finset (Fin 6)).filter fun i => profile.testBit i.val).card

private def firstColor (profile : ℕ) : Bool :=
  color (size profile) (profile.testBit 5)

private theorem outwardColor (p : Fin 64) :
    Erd23Core.cutColor 0xfffefee8fffefee8 0 p.val = some (firstColor p.val) := by
  revert p
  decide +kernel

private theorem outwardCut (p : Fin 64) :
    Erd23Core.cutCross 6 0 0xfffefee8fffefee8 0 p.val =
      if firstColor p.val then 0 else 2 * (size p.val : ℤ) := by
  revert p
  decide +kernel

private theorem outwardUpper (p : Fin 64) :
    ((List.finRange 6).map fun i => if p.val.testBit i.val then (-1 : ℤ) else 0).sum =
      -(size p.val : ℤ) := by
  revert p
  decide +kernel

private def markedPairScore (p : MarkedOutsideKey) : ℤ :=
  let a := p.sizes.left
  let b := p.sizes.right
  let ca := color a p.leftMarked
  let cb := color b p.rightMarked
  let upper := 2 * (0 - (-206)) + 38 * (-(a : ℤ) + -(b : ℤ)) +
    342 * ((if p.sizes.forward then (-1 : ℤ) else 0) + (if p.sizes.backward then -1 else 0))
  let cut := 2 * (0 - 104) + 38 * ((if ca then 0 else 2 * (a : ℤ)) + (if cb then 0 else 2 * (b : ℤ))) +
    342 * (Erd23Core.colorEdge (some ca) (some cb) p.sizes.forward +
      Erd23Core.colorEdge (some cb) (some ca) p.sizes.backward)
  284973400000000000 * upper + 9657796900000000000 * cut

private def emptyPairRows : List (ℕ × PairScoredRow 25 6 103 103 0) :=
  [(284973400000000000, PairScoredRow.ofUpper 0),
   (9657796900000000000, PairScoredRow.ofCut 0 0 0xfffefee8fffefee8 0)]

private theorem emptyPairRows_compress (key : TwoOutsideKey)
    (hl : key.left < 2^6) (hr : key.right < 2^6) :
    (emptyPairRows.map fun (w, r) => (w : ℤ) * r.evaluate key).sum =
      markedPairScore (compressMarkedKey (5 : Fin 6) key) := by
  obtain ⟨a,b,forward,backward⟩ := key
  let la : Fin 64 := ⟨a, hl⟩
  let lb : Fin 64 := ⟨b, hr⟩
  let coreKey : Erd23Core.OutsideKey := ⟨a,b,forward,backward⟩
  have upper := congrFun (core_upperPair (n := 25) (k := 6) (lo := 103) (hi := 103) (word := 0)) coreKey
  have cut := congrFun (core_cutPair (n := 25) (k := 6) (lo := 103) (hi := 103) (word := 0) 0 0xfffefee8fffefee8 0) coreKey
  simp only [emptyPairRows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  change 284973400000000000 * (PairScoredRow.ofUpper (n := 25) (k := 6) (lo := 103) (hi := 103) 0).evaluate
    (proofKey coreKey) + 9657796900000000000 * (PairScoredRow.ofCut (n := 25) (k := 6) (lo := 103) (hi := 103)
      0 0 0xfffefee8fffefee8 0).evaluate (proofKey coreKey) = _
  rw [upper, cut]
  have lUpper := outwardUpper la
  have rUpper := outwardUpper lb
  have lCut := outwardCut la
  have rCut := outwardCut lb
  have lColor := outwardColor la
  have rColor := outwardColor lb
  change ((List.finRange 6).map fun i => if a.testBit i.val then (-1 : ℤ) else 0).sum = -(size a : ℤ) at lUpper
  change ((List.finRange 6).map fun i => if b.testBit i.val then (-1 : ℤ) else 0).sum = -(size b : ℤ) at rUpper
  change Erd23Core.cutCross 6 0 0xfffefee8fffefee8 0 a =
    if firstColor a then 0 else 2 * (size a : ℤ) at lCut
  change Erd23Core.cutCross 6 0 0xfffefee8fffefee8 0 b =
    if firstColor b then 0 else 2 * (size b : ℤ) at rCut
  change Erd23Core.cutColor 0xfffefee8fffefee8 0 a = some (firstColor a) at lColor
  change Erd23Core.cutColor 0xfffefee8fffefee8 0 b = some (firstColor b) at rColor
  simp only [Erd23Core.edgePair, Erd23Core.cutPair, coreKey, lUpper, rUpper, lCut, rCut, lColor, rColor,
    markedPairScore, compressMarkedKey, compressTwoKey, firstColor, size]
  rfl

/-- Evaluate the independent six-root group with at most 28 footprints and six choices
of the distinguished root vertex in each footprint. -/
def markedEmptyScore (B : AdjMatrix 8) : ℤ :=
  120 * ∑ U ∈ edgelessFootprints B 6, ∑ x ∈ U, markedPairScore (markedFootprintKey B U x)

theorem markedEmptyScore_eq (B : AdjMatrix 8) :
    block4 B = markedEmptyScore B := by
  change (EvaluatedRootGroup.prunedPair 0 emptyPairRows).evaluate B (degreePrunedRootSource B 6 0) + 0 = _
  rw [add_zero]
  exact score_pair_edgeless_marked_eq B (5 : Fin 6) emptyPairRows _ markedPairScore emptyPairRows_compress

end Erdos23Certificate103R1H8
