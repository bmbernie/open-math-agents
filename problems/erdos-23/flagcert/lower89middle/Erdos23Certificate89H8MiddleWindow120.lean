import Erdos23Certificate89H8ReplayLifted120
import Erdos23Certificate89H8ReplayFusedHybrid121
import Erdos23Certificate89H8SlimChecked122
import Erdos23Certificate89H8ReplayLifted123
import Erdos23Certificate89H8ReplayLifted124
import Erdos23Certificate89H8ReplayLifted125
import Erdos23Certificate89H8ReplayFusedHybrid126
import Erdos23Certificate89H8ReplayFusedHybrid127
import Erdos23Certificate89H8ReplayLifted128
import Erdos23Certificate89H8ReplayLifted129
import Erdos23Certificate89H8ReplayLifted130
import Erdos23Certificate89H8ReplayLifted131
import Erdos23Certificate89H8ReplayLifted132
import Erdos23Certificate89H8ReplayLifted133
import Erdos23Certificate89H8ReplayLifted134
import FlagHosts8

namespace Erdos23Certificate89H8
open Erd23Core Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 21000


theorem middleWindow120 (i : Fin 15) :
    score (Erdos23Enumeration.matrix 8 (FlagHosts8.masks8[120+i.val]?.getD 0)) < 0 := by
  fin_cases i
  · exact checked120
  · exact checked121
  · exact checked122
  · exact checked123
  · exact checked124
  · exact checked125
  · exact checked126
  · exact checked127
  · exact checked128
  · exact checked129
  · exact checked130
  · exact checked131
  · exact checked132
  · exact checked133
  · exact checked134

end Erdos23Certificate89H8
