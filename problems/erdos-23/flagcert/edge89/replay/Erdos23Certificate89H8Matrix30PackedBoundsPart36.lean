import Erdos23Certificate89H8Matrix30PackedBoundsBase

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erdos23RegularEight Erdos23Certificate89H8Group30
set_option maxHeartbeats 0
set_option maxRecDepth 22000


def slice30_36 : DenseMomentVectors := (vectors.drop 36).take 1
theorem sliceOK30_36 : gramVectorBounds 110 51875 slice30_36 = true := by
  decide +kernel

def slice30_37 : DenseMomentVectors := (vectors.drop 37).take 1
theorem sliceOK30_37 : gramVectorBounds 110 51875 slice30_37 = true := by
  decide +kernel

def slice30_38 : DenseMomentVectors := (vectors.drop 38).take 1
theorem sliceOK30_38 : gramVectorBounds 110 51875 slice30_38 = true := by
  decide +kernel

end Erdos23Certificate89H8Core
