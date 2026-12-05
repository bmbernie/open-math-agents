import Erdos23Certificate89H8Matrix43PackedBoundsBase

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erdos23RegularEight Erdos23Certificate89H8Group43
set_option maxHeartbeats 0
set_option maxRecDepth 22000


def slice43_16 : DenseMomentVectors := (vectors.drop 16).take 1
theorem sliceOK43_16 : gramVectorBounds 81 47035 slice43_16 = true := by
  decide +kernel

def slice43_17 : DenseMomentVectors := (vectors.drop 17).take 1
theorem sliceOK43_17 : gramVectorBounds 81 47035 slice43_17 = true := by
  decide +kernel

def slice43_18 : DenseMomentVectors := (vectors.drop 18).take 1
theorem sliceOK43_18 : gramVectorBounds 81 47035 slice43_18 = true := by
  decide +kernel

def slice43_19 : DenseMomentVectors := (vectors.drop 19).take 1
theorem sliceOK43_19 : gramVectorBounds 81 47035 slice43_19 = true := by
  decide +kernel

end Erdos23Certificate89H8Core
