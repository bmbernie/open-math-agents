import Erdos23Certificate89H8Matrix15Data
import Erdos23Certificate89H8Group15
import PreparedGramRows

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erdos23RegularEight Erdos23Certificate89H8Group15
set_option maxHeartbeats 0
set_option maxRecDepth 18000

def table15 : SparseMomentTable where
  codes := codes
  values := dotMatrix15
  outerSize := rfl
  innerSize := by
    change ∀ i : Fin 46, (dotMatrix15[i.val]'i.isLt).size = 46
    decide +kernel

end Erdos23Certificate89H8Core

