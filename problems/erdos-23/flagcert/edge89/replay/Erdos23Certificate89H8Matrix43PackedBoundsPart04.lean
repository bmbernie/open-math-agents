import Erdos23Certificate89H8Matrix43PackedBoundsBase

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erdos23RegularEight Erdos23Certificate89H8Group43
set_option maxHeartbeats 0
set_option maxRecDepth 22000


def slice43_4 : DenseMomentVectors := (vectors.drop 4).take 1
theorem sliceOK43_4 : gramVectorBounds 81 47035 slice43_4 = true := by
  decide +kernel

def slice43_5 : DenseMomentVectors := (vectors.drop 5).take 1
theorem sliceOK43_5 : gramVectorBounds 81 47035 slice43_5 = true := by
  decide +kernel

def slice43_6 : DenseMomentVectors := (vectors.drop 6).take 1
theorem sliceOK43_6 : gramVectorBounds 81 47035 slice43_6 = true := by
  decide +kernel

def slice43_7 : DenseMomentVectors := (vectors.drop 7).take 1
theorem sliceOK43_7 : gramVectorBounds 81 47035 slice43_7 = true := by
  decide +kernel

end Erdos23Certificate89H8Core
