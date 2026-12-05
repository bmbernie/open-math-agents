import Erdos23Certificate89H8Matrix21Table
namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erdos23RegularEight Erdos23Certificate89H8Group21
set_option maxHeartbeats 0
set_option maxRecDepth 18000

theorem matrixRows21_48 (j : Fin 4) :
    preparedGramRowOK table21 vectors (j.val + 48) = true := by
  fin_cases j <;> decide +kernel

end Erdos23Certificate89H8Core

