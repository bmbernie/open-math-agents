import Erdos23Certificate104To104Matrices

namespace Erdos23Certificate104To104Matrices
open Erdos23Enumeration Erdos23Certificate104To104Vector
set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem row17_24 (i : Fin 6) : preparedGramRowOK table17 vectors17
    (i.val + 24) = true := by
  fin_cases i <;> decide +kernel

end Erdos23Certificate104To104Matrices
