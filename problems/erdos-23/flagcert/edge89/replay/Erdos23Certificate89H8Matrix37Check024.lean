import Erdos23Certificate89H8Matrix37Table
namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erdos23RegularEight Erdos23Certificate89H8Group37
set_option maxHeartbeats 0
set_option maxRecDepth 18000

theorem matrixRows37_24 (j : Fin 4) :
    preparedGramRowOK table37 vectors (j.val + 24) = true := by
  fin_cases j <;> decide +kernel

end Erdos23Certificate89H8Core

