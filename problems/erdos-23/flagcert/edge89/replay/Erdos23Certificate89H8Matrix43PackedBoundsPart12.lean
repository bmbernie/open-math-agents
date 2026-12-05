import Erdos23Certificate89H8Matrix43PackedBoundsBase

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erdos23RegularEight Erdos23Certificate89H8Group43
set_option maxHeartbeats 0
set_option maxRecDepth 22000


def slice43_12 : DenseMomentVectors := (vectors.drop 12).take 1
theorem sliceOK43_12 : gramVectorBounds 81 47035 slice43_12 = true := by
  decide +kernel

def slice43_13 : DenseMomentVectors := (vectors.drop 13).take 1
theorem sliceOK43_13 : gramVectorBounds 81 47035 slice43_13 = true := by
  decide +kernel

def slice43_14 : DenseMomentVectors := (vectors.drop 14).take 1
theorem sliceOK43_14 : gramVectorBounds 81 47035 slice43_14 = true := by
  decide +kernel

def slice43_15 : DenseMomentVectors := (vectors.drop 15).take 1
theorem sliceOK43_15 : gramVectorBounds 81 47035 slice43_15 = true := by
  decide +kernel

end Erdos23Certificate89H8Core
