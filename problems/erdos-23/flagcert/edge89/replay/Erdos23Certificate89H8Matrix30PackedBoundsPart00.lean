import Erdos23Certificate89H8Matrix30PackedBoundsBase

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erdos23RegularEight Erdos23Certificate89H8Group30
set_option maxHeartbeats 0
set_option maxRecDepth 22000


def slice30_0 : DenseMomentVectors := (vectors.drop 0).take 1
theorem sliceOK30_0 : gramVectorBounds 110 51875 slice30_0 = true := by
  decide +kernel

def slice30_1 : DenseMomentVectors := (vectors.drop 1).take 1
theorem sliceOK30_1 : gramVectorBounds 110 51875 slice30_1 = true := by
  decide +kernel

def slice30_2 : DenseMomentVectors := (vectors.drop 2).take 1
theorem sliceOK30_2 : gramVectorBounds 110 51875 slice30_2 = true := by
  decide +kernel

def slice30_3 : DenseMomentVectors := (vectors.drop 3).take 1
theorem sliceOK30_3 : gramVectorBounds 110 51875 slice30_3 = true := by
  decide +kernel

end Erdos23Certificate89H8Core
