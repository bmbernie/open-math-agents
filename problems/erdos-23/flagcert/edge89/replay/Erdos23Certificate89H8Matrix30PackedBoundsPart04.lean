import Erdos23Certificate89H8Matrix30PackedBoundsBase

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erdos23RegularEight Erdos23Certificate89H8Group30
set_option maxHeartbeats 0
set_option maxRecDepth 22000


def slice30_4 : DenseMomentVectors := (vectors.drop 4).take 1
theorem sliceOK30_4 : gramVectorBounds 110 51875 slice30_4 = true := by
  decide +kernel

def slice30_5 : DenseMomentVectors := (vectors.drop 5).take 1
theorem sliceOK30_5 : gramVectorBounds 110 51875 slice30_5 = true := by
  decide +kernel

def slice30_6 : DenseMomentVectors := (vectors.drop 6).take 1
theorem sliceOK30_6 : gramVectorBounds 110 51875 slice30_6 = true := by
  decide +kernel

def slice30_7 : DenseMomentVectors := (vectors.drop 7).take 1
theorem sliceOK30_7 : gramVectorBounds 110 51875 slice30_7 = true := by
  decide +kernel

end Erdos23Certificate89H8Core
