import Erdos23Certificate89H8Matrix31Table
namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erdos23RegularEight Erdos23Certificate89H8Group31
set_option maxHeartbeats 0
set_option maxRecDepth 18000

theorem matrixRows31_44 (j : Fin 4) :
    preparedGramRowOK table31 vectors (j.val + 44) = true := by
  fin_cases j <;> decide +kernel

end Erdos23Certificate89H8Core

