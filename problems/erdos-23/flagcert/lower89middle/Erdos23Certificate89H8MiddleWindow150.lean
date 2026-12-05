import Erdos23Certificate89H8ReplayLifted150
import FlagHosts8

namespace Erdos23Certificate89H8
open Erd23Core Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 21000


theorem middleWindow150 (i : Fin 1) :
    score (Erdos23Enumeration.matrix 8 (FlagHosts8.masks8[150+i.val]?.getD 0)) < 0 := by
  fin_cases i
  · exact checked150

end Erdos23Certificate89H8
