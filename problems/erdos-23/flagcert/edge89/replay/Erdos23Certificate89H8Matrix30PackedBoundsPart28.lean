import Erdos23Certificate89H8Matrix30PackedBoundsBase

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erdos23RegularEight Erdos23Certificate89H8Group30
set_option maxHeartbeats 0
set_option maxRecDepth 22000


def slice30_28 : DenseMomentVectors := (vectors.drop 28).take 1
theorem sliceOK30_28 : gramVectorBounds 110 51875 slice30_28 = true := by
  decide +kernel

def slice30_29 : DenseMomentVectors := (vectors.drop 29).take 1
theorem sliceOK30_29 : gramVectorBounds 110 51875 slice30_29 = true := by
  decide +kernel

def slice30_30 : DenseMomentVectors := (vectors.drop 30).take 1
theorem sliceOK30_30 : gramVectorBounds 110 51875 slice30_30 = true := by
  decide +kernel

def slice30_31 : DenseMomentVectors := (vectors.drop 31).take 1
theorem sliceOK30_31 : gramVectorBounds 110 51875 slice30_31 = true := by
  decide +kernel

end Erdos23Certificate89H8Core
