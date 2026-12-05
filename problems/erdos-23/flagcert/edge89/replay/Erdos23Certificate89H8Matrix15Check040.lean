import Erdos23Certificate89H8Matrix15Table
namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erdos23RegularEight Erdos23Certificate89H8Group15
set_option maxHeartbeats 0
set_option maxRecDepth 18000

theorem matrixRows15_40 (j : Fin 4) :
    preparedGramRowOK table15 vectors (j.val + 40) = true := by
  fin_cases j <;> decide +kernel

end Erdos23Certificate89H8Core

