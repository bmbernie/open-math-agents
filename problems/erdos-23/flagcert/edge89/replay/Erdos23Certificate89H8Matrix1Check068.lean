import Erdos23Certificate89H8Matrix1Table
namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erdos23RegularEight Erdos23Certificate89H8Group1
set_option maxHeartbeats 0
set_option maxRecDepth 18000

theorem matrixRows1_68 (j : Fin 2) :
    preparedGramRowOK table1 vectors (j.val + 68) = true := by
  fin_cases j <;> decide +kernel

end Erdos23Certificate89H8Core

