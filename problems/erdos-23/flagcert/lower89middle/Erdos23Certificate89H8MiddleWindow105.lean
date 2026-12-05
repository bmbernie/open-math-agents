import Erdos23Certificate89H8ReplayLifted105
import Erdos23Certificate89H8ReplayLifted106
import Erdos23Certificate89H8ReplayLifted107
import Erdos23Certificate89H8ReplayFusedHybrid108
import Erdos23Certificate89H8ReplayLifted109
import Erdos23Certificate89H8ReplayLifted110
import Erdos23Certificate89H8ReplayLifted111
import Erdos23Certificate89H8ReplayLifted112
import Erdos23Certificate89H8ReplayLifted113
import Erdos23Certificate89H8ReplayLifted114
import Erdos23Certificate89H8ReplayLifted115
import Erdos23Certificate89H8ReplayLifted116
import Erdos23Certificate89H8ReplayLifted117
import Erdos23Certificate89H8ReplayLifted118
import Erdos23Certificate89H8ReplayLifted119
import FlagHosts8

namespace Erdos23Certificate89H8
open Erd23Core Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 21000


theorem middleWindow105 (i : Fin 15) :
    score (Erdos23Enumeration.matrix 8 (FlagHosts8.masks8[105+i.val]?.getD 0)) < 0 := by
  fin_cases i
  · exact checked105
  · exact checked106
  · exact checked107
  · exact checked108
  · exact checked109
  · exact checked110
  · exact checked111
  · exact checked112
  · exact checked113
  · exact checked114
  · exact checked115
  · exact checked116
  · exact checked117
  · exact checked118
  · exact checked119

end Erdos23Certificate89H8
