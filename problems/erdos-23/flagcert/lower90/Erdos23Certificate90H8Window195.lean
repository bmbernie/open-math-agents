import Erdos23Certificate90H8HostBundle195
import Erdos23Certificate90H8HostBundle200
import Erdos23Certificate90H8HostBundle205

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erdos23Enumeration

theorem checkedWindow195 (i : Fin 15) :
    score (matrix 8 (FlagHosts8.masks8[195+i.val]?.getD 0)) < 0 := by
  fin_cases i
  · exact checked195
  · exact checked196
  · exact checked197
  · exact checked198
  · exact checked199
  · exact checked200
  · exact checked201
  · exact checked202
  · exact checked203
  · exact checked204
  · exact checked205
  · exact checked206
  · exact checked207
  · exact checked208
  · exact checked209

end Erdos23Certificate90H8
