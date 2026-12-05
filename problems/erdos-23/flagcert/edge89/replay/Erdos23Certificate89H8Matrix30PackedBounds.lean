import Erdos23Certificate89H8Matrix30PackedBoundsPart00
import Erdos23Certificate89H8Matrix30PackedBoundsPart04
import Erdos23Certificate89H8Matrix30PackedBoundsPart08
import Erdos23Certificate89H8Matrix30PackedBoundsPart12
import Erdos23Certificate89H8Matrix30PackedBoundsPart16
import Erdos23Certificate89H8Matrix30PackedBoundsPart20
import Erdos23Certificate89H8Matrix30PackedBoundsPart24
import Erdos23Certificate89H8Matrix30PackedBoundsPart28
import Erdos23Certificate89H8Matrix30PackedBoundsPart32
import Erdos23Certificate89H8Matrix30PackedBoundsPart36

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erdos23RegularEight Erdos23Certificate89H8Group30
set_option maxHeartbeats 0
set_option maxRecDepth 22000


theorem digitBound30 : gramVectorBounds 110 51875 vectors = true := by
  have concat : vectors = slice30_0 ++ slice30_1 ++ slice30_2 ++ slice30_3 ++ slice30_4 ++ slice30_5 ++ slice30_6 ++ slice30_7 ++ slice30_8 ++ slice30_9 ++ slice30_10 ++ slice30_11 ++ slice30_12 ++ slice30_13 ++ slice30_14 ++ slice30_15 ++ slice30_16 ++ slice30_17 ++ slice30_18 ++ slice30_19 ++ slice30_20 ++ slice30_21 ++ slice30_22 ++ slice30_23 ++ slice30_24 ++ slice30_25 ++ slice30_26 ++ slice30_27 ++ slice30_28 ++ slice30_29 ++ slice30_30 ++ slice30_31 ++ slice30_32 ++ slice30_33 ++ slice30_34 ++ slice30_35 ++ slice30_36 ++ slice30_37 ++ slice30_38 := rfl
  rw [concat]
  simp only [gramVectorBounds_append, sliceOK30_0, sliceOK30_1, sliceOK30_2, sliceOK30_3, sliceOK30_4, sliceOK30_5, sliceOK30_6, sliceOK30_7, sliceOK30_8, sliceOK30_9, sliceOK30_10, sliceOK30_11, sliceOK30_12, sliceOK30_13, sliceOK30_14, sliceOK30_15, sliceOK30_16, sliceOK30_17, sliceOK30_18, sliceOK30_19, sliceOK30_20, sliceOK30_21, sliceOK30_22, sliceOK30_23, sliceOK30_24, sliceOK30_25, sliceOK30_26, sliceOK30_27, sliceOK30_28, sliceOK30_29, sliceOK30_30, sliceOK30_31, sliceOK30_32, sliceOK30_33, sliceOK30_34, sliceOK30_35, sliceOK30_36, sliceOK30_37, sliceOK30_38, Bool.and_self]

theorem dotBound30 : (vectors.map fun row => (row.1 : ℤ)).sum *
    ((51875 : ℤ) * 51875) ≤ 17984208624561283809375000 := by decide +kernel

end Erdos23Certificate89H8Core
