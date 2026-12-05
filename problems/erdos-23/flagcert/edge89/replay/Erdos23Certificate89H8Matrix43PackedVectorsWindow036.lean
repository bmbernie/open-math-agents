import Erdos23Certificate89H8Matrix43PackedVectorsData

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erdos23RegularEight Erdos23Certificate89H8Group43
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

theorem packWindow43_36 (j : Fin 4) :
    packedInputs43[j.val+36]? = expectedPacks43[j.val+36]? := by
  fin_cases j <;> decide +kernel

end Erdos23Certificate89H8Core

