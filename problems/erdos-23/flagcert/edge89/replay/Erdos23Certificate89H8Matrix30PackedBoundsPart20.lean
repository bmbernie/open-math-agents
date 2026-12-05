import Erdos23Certificate89H8Matrix30PackedBoundsBase

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erdos23RegularEight Erdos23Certificate89H8Group30
set_option maxHeartbeats 0
set_option maxRecDepth 22000


def slice30_20 : DenseMomentVectors := (vectors.drop 20).take 1
theorem sliceOK30_20 : gramVectorBounds 110 51875 slice30_20 = true := by
  decide +kernel

def slice30_21 : DenseMomentVectors := (vectors.drop 21).take 1
theorem sliceOK30_21 : gramVectorBounds 110 51875 slice30_21 = true := by
  decide +kernel

def slice30_22 : DenseMomentVectors := (vectors.drop 22).take 1
theorem sliceOK30_22 : gramVectorBounds 110 51875 slice30_22 = true := by
  decide +kernel

def slice30_23 : DenseMomentVectors := (vectors.drop 23).take 1
theorem sliceOK30_23 : gramVectorBounds 110 51875 slice30_23 = true := by
  decide +kernel

end Erdos23Certificate89H8Core
