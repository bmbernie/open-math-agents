import Erdos23Certificate89H8ReplayFusedHybrid135
import Erdos23Certificate89H8ReplayFusedHybrid136
import Erdos23Certificate89H8ReplayHybrid137
import Erdos23Certificate89H8ReplayFusedHybrid138
import Erdos23Certificate89H8ReplayFusedHybrid139
import Erdos23Certificate89H8ReplayFusedHybrid140
import Erdos23Certificate89H8ReplayHybrid141
import Erdos23Certificate89H8ReplayHybrid142
import Erdos23Certificate89H8ReplayLifted143
import Erdos23Certificate89H8ReplayLifted144
import Erdos23Certificate89H8ReplayLifted145
import Erdos23Certificate89H8ReplayLifted146
import Erdos23Certificate89H8ReplayLifted147
import Erdos23Certificate89H8ReplayLifted148
import Erdos23Certificate89H8ReplayLifted149
import FlagHosts8

namespace Erdos23Certificate89H8
open Erd23Core Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 21000


theorem middleWindow135 (i : Fin 15) :
    score (Erdos23Enumeration.matrix 8 (FlagHosts8.masks8[135+i.val]?.getD 0)) < 0 := by
  fin_cases i
  · exact checked135
  · exact checked136
  · exact checked137
  · exact checked138
  · exact checked139
  · exact checked140
  · exact checked141
  · exact checked142
  · exact checked143
  · exact checked144
  · exact checked145
  · exact checked146
  · exact checked147
  · exact checked148
  · exact checked149

end Erdos23Certificate89H8
