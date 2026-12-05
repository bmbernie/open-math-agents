import Erdos23Certificate103R1H8CoreBridge
import IndependentFootprintReplay

namespace Erdos23Certificate103R1H8

open Erdos23Enumeration Finset

private theorem edgeTerm_rootPerm (B : AdjMatrix h) (x y : List (Fin h))
    (perm : x.Perm y) (P : AdjMatrix k) (sign R threshold : ℤ) :
    compactEdgeTerm B x P sign R threshold = compactEdgeTerm B y P sign R threshold := by
  have contents (v : Fin h) : x.contains v = y.contains v := by
    apply Bool.eq_iff_iff.mpr
    simpa only [List.contains_iff_mem] using (perm.mem_iff (a := v))
  have outside : compactOutside x = compactOutside y := by
    simp only [compactOutside, contents]
  have cross (z : Fin h) : (x.map fun v => adjWeight B sign v z).sum =
      (y.map fun v => adjWeight B sign v z).sum := (perm.map _).sum_eq
  simp only [compactEdgeTerm, outside, cross]

private theorem rootList_toFinset (e : Fin k ↪ Fin h) : (List.ofFn e).toFinset = rootFootprint e := by
  ext x
  simp [rootFootprint, List.mem_ofFn]

private def footprintVertices (U : Finset (Fin h)) : List (Fin h) :=
  (List.finRange h).filter (fun v => v ∈ U)

private theorem rootList_perm (e : Fin k ↪ Fin h) :
    (List.ofFn e).Perm (footprintVertices (rootFootprint e)) := by
  apply List.perm_of_nodup_nodup_toFinset_eq
  · exact List.nodup_ofFn.mpr e.injective
  · exact (List.nodup_finRange _).filter _
  · rw [rootList_toFinset]
    ext v
    simp [footprintVertices]

def footprintUpperScore (B : AdjMatrix 8) : ℤ :=
  (Nat.factorial 5 : ℤ) * ∑ U ∈ edgelessFootprints B 5, 4583833600000000000 *
    compactEdgeTerm B (footprintVertices U) (matrix 5 0) (-1) 20 (-206)

theorem footprintUpperScore_eq (B : AdjMatrix 8) :
    block1 B = footprintUpperScore B := by
  change Erdos23Certificate103R1H8Group3.group.evaluate B (degreePrunedRootSource B 5 0) + 0 = _
  rw [add_zero]
  have roots : degreePrunedRootSource B 5 0 =
      (inferInstance : Fintype (MatchingRoot B (matrix 5 0))) := Subsingleton.elim _ _
  rw [roots]
  simp only [Erdos23Certificate103R1H8Group3.group, EvaluatedRootGroup.plain,
    cachedGroupedScoreExec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  change (∑ e : MatchingRoot B (matrix 5 0), 4583833600000000000 *
    compactEdgeTerm B (List.ofFn e.1) (matrix 5 0) (-1) 20 (-206)) = _
  rw [footprintUpperScore, ← sum_edgelessFootprints]
  exact sum_congr rfl fun e _ => congrArg (fun z => 4583833600000000000 * z)
    (edgeTerm_rootPerm B _ _ (rootList_perm e.1) _ _ _ _)

end Erdos23Certificate103R1H8


