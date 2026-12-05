import Erdos23Certificate89H8ReplayFusedHybrid090
import Erdos23Certificate89H8ReplayFusedHybrid091
import Erdos23Certificate89H8ReplayLifted092
import Erdos23Certificate89H8ReplayFusedHybrid093
import Erdos23Certificate89H8ReplayLifted094
import Erdos23Certificate89H8ReplayFusedHybrid095
import Erdos23Certificate89H8ReplayFusedHybrid096
import Erdos23Certificate89H8ReplayHybrid097
import Erdos23Certificate89H8ReplayFusedHybrid098
import Erdos23Certificate89H8ReplayHybrid099
import Erdos23Certificate89H8ReplayFusedHybrid100
import Erdos23Certificate89H8ReplayFusedHybrid101
import Erdos23Certificate89H8ReplayHybrid102
import Erdos23Certificate89H8ReplayHybrid103
import Erdos23Certificate89H8ReplayHybrid104
import FlagHosts8

namespace Erdos23Certificate89H8
open Erd23Core Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 21000


theorem middleWindow90 (i : Fin 15) :
    score (Erdos23Enumeration.matrix 8 (FlagHosts8.masks8[90+i.val]?.getD 0)) < 0 := by
  fin_cases i
  · exact checked90
  · exact checked91
  · exact checked92
  · exact checked93
  · exact checked94
  · exact checked95
  · exact checked96
  · exact checked97
  · exact checked98
  · exact checked99
  · exact checked100
  · exact checked101
  · exact checked102
  · exact checked103
  · exact checked104

end Erdos23Certificate89H8
