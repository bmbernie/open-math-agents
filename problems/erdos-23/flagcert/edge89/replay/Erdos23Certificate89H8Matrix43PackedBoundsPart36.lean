import Erdos23Certificate89H8Matrix43PackedBoundsBase

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erdos23RegularEight Erdos23Certificate89H8Group43
set_option maxHeartbeats 0
set_option maxRecDepth 22000


def slice43_36 : DenseMomentVectors := (vectors.drop 36).take 1
theorem sliceOK43_36 : gramVectorBounds 81 47035 slice43_36 = true := by
  decide +kernel

def slice43_37 : DenseMomentVectors := (vectors.drop 37).take 1
theorem sliceOK43_37 : gramVectorBounds 81 47035 slice43_37 = true := by
  decide +kernel

def slice43_38 : DenseMomentVectors := (vectors.drop 38).take 1
theorem sliceOK43_38 : gramVectorBounds 81 47035 slice43_38 = true := by
  decide +kernel

def slice43_39 : DenseMomentVectors := (vectors.drop 39).take 1
theorem sliceOK43_39 : gramVectorBounds 81 47035 slice43_39 = true := by
  decide +kernel

end Erdos23Certificate89H8Core
