import Erdos23Certificate89H8Matrix43PackedBoundsBase

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erdos23RegularEight Erdos23Certificate89H8Group43
set_option maxHeartbeats 0
set_option maxRecDepth 22000


def slice43_32 : DenseMomentVectors := (vectors.drop 32).take 1
theorem sliceOK43_32 : gramVectorBounds 81 47035 slice43_32 = true := by
  decide +kernel

def slice43_33 : DenseMomentVectors := (vectors.drop 33).take 1
theorem sliceOK43_33 : gramVectorBounds 81 47035 slice43_33 = true := by
  decide +kernel

def slice43_34 : DenseMomentVectors := (vectors.drop 34).take 1
theorem sliceOK43_34 : gramVectorBounds 81 47035 slice43_34 = true := by
  decide +kernel

def slice43_35 : DenseMomentVectors := (vectors.drop 35).take 1
theorem sliceOK43_35 : gramVectorBounds 81 47035 slice43_35 = true := by
  decide +kernel

end Erdos23Certificate89H8Core
