import Erdos23Certificate89H8Matrix48Table
namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erdos23RegularEight Erdos23Certificate89H8Group48
set_option maxHeartbeats 0
set_option maxRecDepth 18000

theorem matrixRows48_20 (j : Fin 4) :
    preparedGramRowOK table48 vectors (j.val + 20) = true := by
  fin_cases j <;> decide +kernel

end Erdos23Certificate89H8Core

