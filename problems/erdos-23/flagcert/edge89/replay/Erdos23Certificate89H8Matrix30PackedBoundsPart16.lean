import Erdos23Certificate89H8Matrix30PackedBoundsBase

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erdos23RegularEight Erdos23Certificate89H8Group30
set_option maxHeartbeats 0
set_option maxRecDepth 22000


def slice30_16 : DenseMomentVectors := (vectors.drop 16).take 1
theorem sliceOK30_16 : gramVectorBounds 110 51875 slice30_16 = true := by
  decide +kernel

def slice30_17 : DenseMomentVectors := (vectors.drop 17).take 1
theorem sliceOK30_17 : gramVectorBounds 110 51875 slice30_17 = true := by
  decide +kernel

def slice30_18 : DenseMomentVectors := (vectors.drop 18).take 1
theorem sliceOK30_18 : gramVectorBounds 110 51875 slice30_18 = true := by
  decide +kernel

def slice30_19 : DenseMomentVectors := (vectors.drop 19).take 1
theorem sliceOK30_19 : gramVectorBounds 110 51875 slice30_19 = true := by
  decide +kernel

end Erdos23Certificate89H8Core
