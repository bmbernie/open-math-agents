import Erdos23Certificate89H8Matrix4Table
import PackedGramRows

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erdos23RegularEight Erdos23Certificate89H8Group4
set_option maxHeartbeats 0
set_option maxRecDepth 22000


def radix4 : Int := 9671406556917033397649408

private def slice0 : DenseMomentVectors := (vectors.drop 0).take 1
private theorem sliceOK0 : gramVectorBounds 177 63906 slice0 = true := by
  decide +kernel

private def slice1 : DenseMomentVectors := (vectors.drop 1).take 1
private theorem sliceOK1 : gramVectorBounds 177 63906 slice1 = true := by
  decide +kernel

private def slice2 : DenseMomentVectors := (vectors.drop 2).take 1
private theorem sliceOK2 : gramVectorBounds 177 63906 slice2 = true := by
  decide +kernel

private def slice3 : DenseMomentVectors := (vectors.drop 3).take 1
private theorem sliceOK3 : gramVectorBounds 177 63906 slice3 = true := by
  decide +kernel

private def slice4 : DenseMomentVectors := (vectors.drop 4).take 1
private theorem sliceOK4 : gramVectorBounds 177 63906 slice4 = true := by
  decide +kernel

private def slice5 : DenseMomentVectors := (vectors.drop 5).take 1
private theorem sliceOK5 : gramVectorBounds 177 63906 slice5 = true := by
  decide +kernel

private def slice6 : DenseMomentVectors := (vectors.drop 6).take 1
private theorem sliceOK6 : gramVectorBounds 177 63906 slice6 = true := by
  decide +kernel

private def slice7 : DenseMomentVectors := (vectors.drop 7).take 1
private theorem sliceOK7 : gramVectorBounds 177 63906 slice7 = true := by
  decide +kernel

private def slice8 : DenseMomentVectors := (vectors.drop 8).take 1
private theorem sliceOK8 : gramVectorBounds 177 63906 slice8 = true := by
  decide +kernel

private def slice9 : DenseMomentVectors := (vectors.drop 9).take 1
private theorem sliceOK9 : gramVectorBounds 177 63906 slice9 = true := by
  decide +kernel

theorem digitBound4 : gramVectorBounds 177 63906 vectors = true := by
  have concat : vectors = slice0 ++ slice1 ++ slice2 ++ slice3 ++ slice4 ++ slice5 ++ slice6 ++ slice7 ++ slice8 ++ slice9 := rfl
  rw [concat]
  simp only [gramVectorBounds_append, sliceOK0, sliceOK1, sliceOK2, sliceOK3, sliceOK4, sliceOK5, sliceOK6, sliceOK7, sliceOK8, sliceOK9, Bool.and_self]

theorem dotBound4 : (vectors.map fun row => (row.1 : ℤ)).sum *
    ((63906 : ℤ) * 63906) ≤ 2225647980828142815230748 := by decide +kernel

end Erdos23Certificate89H8Core
