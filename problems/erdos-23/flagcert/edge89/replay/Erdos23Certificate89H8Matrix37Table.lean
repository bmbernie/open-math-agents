import Erdos23Certificate89H8Matrix37Data
import Erdos23Certificate89H8Group37
import PreparedGramRows

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erdos23RegularEight Erdos23Certificate89H8Group37
set_option maxHeartbeats 0
set_option maxRecDepth 18000

def table37 : SparseMomentTable where
  codes := codes
  values := dotMatrix37
  outerSize := rfl
  innerSize := by
    change ∀ i : Fin 32, (dotMatrix37[i.val]'i.isLt).size = 32
    decide +kernel

end Erdos23Certificate89H8Core

