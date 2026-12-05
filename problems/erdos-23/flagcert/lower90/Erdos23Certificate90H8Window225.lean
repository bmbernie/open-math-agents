import Erdos23Certificate90H8HostBundle225
import Erdos23Certificate90H8HostBundle230
import Erdos23Certificate90H8HostBundle235

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erdos23Enumeration

theorem checkedWindow225 (i : Fin 15) :
    score (matrix 8 (FlagHosts8.masks8[225+i.val]?.getD 0)) < 0 := by
  fin_cases i
  · exact checked225
  · exact checked226
  · exact checked227
  · exact checked228
  · exact checked229
  · exact checked230
  · exact checked231
  · exact checked232
  · exact checked233
  · exact checked234
  · exact checked235
  · exact checked236
  · exact checked237
  · exact checked238
  · exact checked239

end Erdos23Certificate90H8
