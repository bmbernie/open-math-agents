import Erdos23Certificate89H8Matrix30PackedBoundsBase

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erdos23RegularEight Erdos23Certificate89H8Group30
set_option maxHeartbeats 0
set_option maxRecDepth 22000


def slice30_32 : DenseMomentVectors := (vectors.drop 32).take 1
theorem sliceOK30_32 : gramVectorBounds 110 51875 slice30_32 = true := by
  decide +kernel

def slice30_33 : DenseMomentVectors := (vectors.drop 33).take 1
theorem sliceOK30_33 : gramVectorBounds 110 51875 slice30_33 = true := by
  decide +kernel

def slice30_34 : DenseMomentVectors := (vectors.drop 34).take 1
theorem sliceOK30_34 : gramVectorBounds 110 51875 slice30_34 = true := by
  decide +kernel

def slice30_35 : DenseMomentVectors := (vectors.drop 35).take 1
theorem sliceOK30_35 : gramVectorBounds 110 51875 slice30_35 = true := by
  decide +kernel

end Erdos23Certificate89H8Core
