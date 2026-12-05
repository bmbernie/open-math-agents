import Erdos23Certificate89H8Matrix43PackedBoundsPart00
import Erdos23Certificate89H8Matrix43PackedBoundsPart04
import Erdos23Certificate89H8Matrix43PackedBoundsPart08
import Erdos23Certificate89H8Matrix43PackedBoundsPart12
import Erdos23Certificate89H8Matrix43PackedBoundsPart16
import Erdos23Certificate89H8Matrix43PackedBoundsPart20
import Erdos23Certificate89H8Matrix43PackedBoundsPart24
import Erdos23Certificate89H8Matrix43PackedBoundsPart28
import Erdos23Certificate89H8Matrix43PackedBoundsPart32
import Erdos23Certificate89H8Matrix43PackedBoundsPart36

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erdos23RegularEight Erdos23Certificate89H8Group43
set_option maxHeartbeats 0
set_option maxRecDepth 22000


theorem digitBound43 : gramVectorBounds 81 47035 vectors = true := by
  have concat : vectors = slice43_0 ++ slice43_1 ++ slice43_2 ++ slice43_3 ++ slice43_4 ++ slice43_5 ++ slice43_6 ++ slice43_7 ++ slice43_8 ++ slice43_9 ++ slice43_10 ++ slice43_11 ++ slice43_12 ++ slice43_13 ++ slice43_14 ++ slice43_15 ++ slice43_16 ++ slice43_17 ++ slice43_18 ++ slice43_19 ++ slice43_20 ++ slice43_21 ++ slice43_22 ++ slice43_23 ++ slice43_24 ++ slice43_25 ++ slice43_26 ++ slice43_27 ++ slice43_28 ++ slice43_29 ++ slice43_30 ++ slice43_31 ++ slice43_32 ++ slice43_33 ++ slice43_34 ++ slice43_35 ++ slice43_36 ++ slice43_37 ++ slice43_38 ++ slice43_39 := rfl
  rw [concat]
  simp only [gramVectorBounds_append, sliceOK43_0, sliceOK43_1, sliceOK43_2, sliceOK43_3, sliceOK43_4, sliceOK43_5, sliceOK43_6, sliceOK43_7, sliceOK43_8, sliceOK43_9, sliceOK43_10, sliceOK43_11, sliceOK43_12, sliceOK43_13, sliceOK43_14, sliceOK43_15, sliceOK43_16, sliceOK43_17, sliceOK43_18, sliceOK43_19, sliceOK43_20, sliceOK43_21, sliceOK43_22, sliceOK43_23, sliceOK43_24, sliceOK43_25, sliceOK43_26, sliceOK43_27, sliceOK43_28, sliceOK43_29, sliceOK43_30, sliceOK43_31, sliceOK43_32, sliceOK43_33, sliceOK43_34, sliceOK43_35, sliceOK43_36, sliceOK43_37, sliceOK43_38, sliceOK43_39, Bool.and_self]

theorem dotBound43 : (vectors.map fun row => (row.1 : ℤ)).sum *
    ((47035 : ℤ) * 47035) ≤ 19172746438348304877269700 := by decide +kernel

end Erdos23Certificate89H8Core
