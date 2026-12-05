import Erdos23Certificate89H8Matrix43PackedBoundsBase

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erdos23RegularEight Erdos23Certificate89H8Group43
set_option maxHeartbeats 0
set_option maxRecDepth 22000


def slice43_8 : DenseMomentVectors := (vectors.drop 8).take 1
theorem sliceOK43_8 : gramVectorBounds 81 47035 slice43_8 = true := by
  decide +kernel

def slice43_9 : DenseMomentVectors := (vectors.drop 9).take 1
theorem sliceOK43_9 : gramVectorBounds 81 47035 slice43_9 = true := by
  decide +kernel

def slice43_10 : DenseMomentVectors := (vectors.drop 10).take 1
theorem sliceOK43_10 : gramVectorBounds 81 47035 slice43_10 = true := by
  decide +kernel

def slice43_11 : DenseMomentVectors := (vectors.drop 11).take 1
theorem sliceOK43_11 : gramVectorBounds 81 47035 slice43_11 = true := by
  decide +kernel

end Erdos23Certificate89H8Core
