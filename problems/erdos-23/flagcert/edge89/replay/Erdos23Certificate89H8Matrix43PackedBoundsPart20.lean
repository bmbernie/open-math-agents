import Erdos23Certificate89H8Matrix43PackedBoundsBase

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erdos23RegularEight Erdos23Certificate89H8Group43
set_option maxHeartbeats 0
set_option maxRecDepth 22000


def slice43_20 : DenseMomentVectors := (vectors.drop 20).take 1
theorem sliceOK43_20 : gramVectorBounds 81 47035 slice43_20 = true := by
  decide +kernel

def slice43_21 : DenseMomentVectors := (vectors.drop 21).take 1
theorem sliceOK43_21 : gramVectorBounds 81 47035 slice43_21 = true := by
  decide +kernel

def slice43_22 : DenseMomentVectors := (vectors.drop 22).take 1
theorem sliceOK43_22 : gramVectorBounds 81 47035 slice43_22 = true := by
  decide +kernel

def slice43_23 : DenseMomentVectors := (vectors.drop 23).take 1
theorem sliceOK43_23 : gramVectorBounds 81 47035 slice43_23 = true := by
  decide +kernel

end Erdos23Certificate89H8Core
