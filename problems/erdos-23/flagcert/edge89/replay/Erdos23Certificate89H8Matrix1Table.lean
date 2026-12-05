import Erdos23Certificate89H8Matrix1Data
import Erdos23Certificate89H8Group1
import PreparedGramRows

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erdos23RegularEight Erdos23Certificate89H8Group1
set_option maxHeartbeats 0
set_option maxRecDepth 18000

def table1 : SparseMomentTable where
  codes := codes
  values := dotMatrix1
  outerSize := rfl
  innerSize := by
    change ∀ i : Fin 70, (dotMatrix1[i.val]'i.isLt).size = 70
    decide +kernel

end Erdos23Certificate89H8Core

