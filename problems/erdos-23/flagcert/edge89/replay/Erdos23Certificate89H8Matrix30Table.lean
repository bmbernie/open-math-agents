import Erdos23Certificate89H8Matrix30Data
import Erdos23Certificate89H8Group30
import PreparedGramRows

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erdos23RegularEight Erdos23Certificate89H8Group30
set_option maxHeartbeats 0
set_option maxRecDepth 18000

def table30 : SparseMomentTable where
  codes := codes
  values := dotMatrix30
  outerSize := rfl
  innerSize := by
    change ∀ i : Fin 110, (dotMatrix30[i.val]'i.isLt).size = 110
    decide +kernel

end Erdos23Certificate89H8Core

