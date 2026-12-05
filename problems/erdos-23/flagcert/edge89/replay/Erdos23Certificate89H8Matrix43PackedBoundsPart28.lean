import Erdos23Certificate89H8Matrix43PackedBoundsBase

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erdos23RegularEight Erdos23Certificate89H8Group43
set_option maxHeartbeats 0
set_option maxRecDepth 22000


def slice43_28 : DenseMomentVectors := (vectors.drop 28).take 1
theorem sliceOK43_28 : gramVectorBounds 81 47035 slice43_28 = true := by
  decide +kernel

def slice43_29 : DenseMomentVectors := (vectors.drop 29).take 1
theorem sliceOK43_29 : gramVectorBounds 81 47035 slice43_29 = true := by
  decide +kernel

def slice43_30 : DenseMomentVectors := (vectors.drop 30).take 1
theorem sliceOK43_30 : gramVectorBounds 81 47035 slice43_30 = true := by
  decide +kernel

def slice43_31 : DenseMomentVectors := (vectors.drop 31).take 1
theorem sliceOK43_31 : gramVectorBounds 81 47035 slice43_31 = true := by
  decide +kernel

end Erdos23Certificate89H8Core
