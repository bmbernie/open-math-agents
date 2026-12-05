import Erdos23Certificate89H8Matrix30PackedBoundsBase

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erdos23RegularEight Erdos23Certificate89H8Group30
set_option maxHeartbeats 0
set_option maxRecDepth 22000


def slice30_8 : DenseMomentVectors := (vectors.drop 8).take 1
theorem sliceOK30_8 : gramVectorBounds 110 51875 slice30_8 = true := by
  decide +kernel

def slice30_9 : DenseMomentVectors := (vectors.drop 9).take 1
theorem sliceOK30_9 : gramVectorBounds 110 51875 slice30_9 = true := by
  decide +kernel

def slice30_10 : DenseMomentVectors := (vectors.drop 10).take 1
theorem sliceOK30_10 : gramVectorBounds 110 51875 slice30_10 = true := by
  decide +kernel

def slice30_11 : DenseMomentVectors := (vectors.drop 11).take 1
theorem sliceOK30_11 : gramVectorBounds 110 51875 slice30_11 = true := by
  decide +kernel

end Erdos23Certificate89H8Core
