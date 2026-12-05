import Erdos23Certificate89H8Matrix48Data
import Erdos23Certificate89H8Group48
import PreparedGramRows

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erdos23RegularEight Erdos23Certificate89H8Group48
set_option maxHeartbeats 0
set_option maxRecDepth 18000

def table48 : SparseMomentTable where
  codes := codes
  values := dotMatrix48
  outerSize := rfl
  innerSize := by
    change ∀ i : Fin 50, (dotMatrix48[i.val]'i.isLt).size = 50
    decide +kernel

end Erdos23Certificate89H8Core

