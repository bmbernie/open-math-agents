import Erdos23Certificate89H8Matrix30PackedBoundsBase

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erdos23RegularEight Erdos23Certificate89H8Group30
set_option maxHeartbeats 0
set_option maxRecDepth 22000


def slice30_12 : DenseMomentVectors := (vectors.drop 12).take 1
theorem sliceOK30_12 : gramVectorBounds 110 51875 slice30_12 = true := by
  decide +kernel

def slice30_13 : DenseMomentVectors := (vectors.drop 13).take 1
theorem sliceOK30_13 : gramVectorBounds 110 51875 slice30_13 = true := by
  decide +kernel

def slice30_14 : DenseMomentVectors := (vectors.drop 14).take 1
theorem sliceOK30_14 : gramVectorBounds 110 51875 slice30_14 = true := by
  decide +kernel

def slice30_15 : DenseMomentVectors := (vectors.drop 15).take 1
theorem sliceOK30_15 : gramVectorBounds 110 51875 slice30_15 = true := by
  decide +kernel

end Erdos23Certificate89H8Core
