import Erdos23Certificate89H8Matrix29Data
import Erdos23Certificate89H8Group29
import PreparedGramRows

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erdos23RegularEight Erdos23Certificate89H8Group29
set_option maxHeartbeats 0
set_option maxRecDepth 18000

def table29 : SparseMomentTable where
  codes := codes
  values := dotMatrix29
  outerSize := rfl
  innerSize := by
    change ∀ i : Fin 12, (dotMatrix29[i.val]'i.isLt).size = 12
    decide +kernel

end Erdos23Certificate89H8Core

