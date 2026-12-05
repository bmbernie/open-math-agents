import Erdos23Certificate89H8Matrix21Data
import Erdos23Certificate89H8Group21
import PreparedGramRows

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erdos23RegularEight Erdos23Certificate89H8Group21
set_option maxHeartbeats 0
set_option maxRecDepth 18000

def table21 : SparseMomentTable where
  codes := codes
  values := dotMatrix21
  outerSize := rfl
  innerSize := by
    change ∀ i : Fin 57, (dotMatrix21[i.val]'i.isLt).size = 57
    decide +kernel

end Erdos23Certificate89H8Core

