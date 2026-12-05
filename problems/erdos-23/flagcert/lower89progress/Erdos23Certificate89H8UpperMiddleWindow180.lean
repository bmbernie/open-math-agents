import Erdos23Certificate89H8ReplayHybrid180
import Erdos23Certificate89H8ReplayLifted181
import Erdos23Certificate89H8ReplayLifted182
import Erdos23Certificate89H8ReplayLifted183
import Erdos23Certificate89H8ReplayLifted184
import Erdos23Certificate89H8ReplayLifted185
import Erdos23Certificate89H8ReplayLifted186
import Erdos23Certificate89H8ReplayLifted187
import Erdos23Certificate89H8ReplayLifted188
import Erdos23Certificate89H8ReplayLifted189
import Erdos23Certificate89H8ReplayLifted190
import Erdos23Certificate89H8ReplayLifted191
import Erdos23Certificate89H8ReplayLifted192
import Erdos23Certificate89H8ReplayLifted193
import Erdos23Certificate89H8ReplayLifted194
import FlagHosts8

namespace Erdos23Certificate89H8
open Erd23Core Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 21000


theorem upperMiddleWindow180 (i : Fin 15) :
    score (Erdos23Enumeration.matrix 8 (FlagHosts8.masks8[180+i.val]?.getD 0)) < 0 := by
  fin_cases i
  · exact checked180
  · exact checked181
  · exact checked182
  · exact checked183
  · exact checked184
  · exact checked185
  · exact checked186
  · exact checked187
  · exact checked188
  · exact checked189
  · exact checked190
  · exact checked191
  · exact checked192
  · exact checked193
  · exact checked194

end Erdos23Certificate89H8
