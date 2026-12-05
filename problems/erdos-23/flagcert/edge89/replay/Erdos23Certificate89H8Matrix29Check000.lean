import Erdos23Certificate89H8Matrix29Table
namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erdos23RegularEight Erdos23Certificate89H8Group29
set_option maxHeartbeats 0
set_option maxRecDepth 18000

theorem matrixRows29_0 (j : Fin 4) :
    preparedGramRowOK table29 vectors (j.val + 0) = true := by
  fin_cases j <;> decide +kernel

end Erdos23Certificate89H8Core

