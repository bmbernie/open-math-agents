import Erdos23Certificate89H8Matrix30PackedVectorsData

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erdos23RegularEight Erdos23Certificate89H8Group30
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

theorem packWindow30_12 (j : Fin 4) :
    packedInputs30[j.val+12]? = expectedPacks30[j.val+12]? := by
  fin_cases j <;> decide +kernel

end Erdos23Certificate89H8Core

