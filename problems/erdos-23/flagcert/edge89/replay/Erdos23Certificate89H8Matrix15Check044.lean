import Erdos23Certificate89H8Matrix15Table
namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erdos23RegularEight Erdos23Certificate89H8Group15
set_option maxHeartbeats 0
set_option maxRecDepth 18000

theorem matrixRows15_44 (j : Fin 2) :
    preparedGramRowOK table15 vectors (j.val + 44) = true := by
  fin_cases j <;> decide +kernel

end Erdos23Certificate89H8Core

