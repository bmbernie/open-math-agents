import Erdos23Certificate89H8Matrix51Data
import Erdos23Certificate89H8Group51
import PreparedGramRows

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erdos23RegularEight Erdos23Certificate89H8Group51
set_option maxHeartbeats 0
set_option maxRecDepth 18000

def table51 : SparseMomentTable where
  codes := codes
  values := dotMatrix51
  outerSize := rfl
  innerSize := by
    change ∀ i : Fin 6, (dotMatrix51[i.val]'i.isLt).size = 6
    decide +kernel

end Erdos23Certificate89H8Core

