import Erdos23Certificate89H8Matrix4Data
import Erdos23Certificate89H8Group4
import PreparedGramRows

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erdos23RegularEight Erdos23Certificate89H8Group4
set_option maxHeartbeats 0
set_option maxRecDepth 18000

def table4 : SparseMomentTable where
  codes := codes
  values := dotMatrix4
  outerSize := rfl
  innerSize := by
    change ∀ i : Fin 177, (dotMatrix4[i.val]'i.isLt).size = 177
    decide +kernel

end Erdos23Certificate89H8Core

