import Erdos23Certificate89H8Matrix43PackedBoundsBase

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erdos23RegularEight Erdos23Certificate89H8Group43
set_option maxHeartbeats 0
set_option maxRecDepth 22000


def slice43_0 : DenseMomentVectors := (vectors.drop 0).take 1
theorem sliceOK43_0 : gramVectorBounds 81 47035 slice43_0 = true := by
  decide +kernel

def slice43_1 : DenseMomentVectors := (vectors.drop 1).take 1
theorem sliceOK43_1 : gramVectorBounds 81 47035 slice43_1 = true := by
  decide +kernel

def slice43_2 : DenseMomentVectors := (vectors.drop 2).take 1
theorem sliceOK43_2 : gramVectorBounds 81 47035 slice43_2 = true := by
  decide +kernel

def slice43_3 : DenseMomentVectors := (vectors.drop 3).take 1
theorem sliceOK43_3 : gramVectorBounds 81 47035 slice43_3 = true := by
  decide +kernel

end Erdos23Certificate89H8Core
