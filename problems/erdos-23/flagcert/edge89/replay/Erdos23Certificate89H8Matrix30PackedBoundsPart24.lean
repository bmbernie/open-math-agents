import Erdos23Certificate89H8Matrix30PackedBoundsBase

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erdos23RegularEight Erdos23Certificate89H8Group30
set_option maxHeartbeats 0
set_option maxRecDepth 22000


def slice30_24 : DenseMomentVectors := (vectors.drop 24).take 1
theorem sliceOK30_24 : gramVectorBounds 110 51875 slice30_24 = true := by
  decide +kernel

def slice30_25 : DenseMomentVectors := (vectors.drop 25).take 1
theorem sliceOK30_25 : gramVectorBounds 110 51875 slice30_25 = true := by
  decide +kernel

def slice30_26 : DenseMomentVectors := (vectors.drop 26).take 1
theorem sliceOK30_26 : gramVectorBounds 110 51875 slice30_26 = true := by
  decide +kernel

def slice30_27 : DenseMomentVectors := (vectors.drop 27).take 1
theorem sliceOK30_27 : gramVectorBounds 110 51875 slice30_27 = true := by
  decide +kernel

end Erdos23Certificate89H8Core
