import Erdos23Certificate90H8HostBundle090
import Erdos23Certificate90H8HostBundle095
import Erdos23Certificate90H8HostBundle100

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erdos23Enumeration

theorem checkedWindow90 (i : Fin 15) :
    score (matrix 8 (FlagHosts8.masks8[90+i.val]?.getD 0)) < 0 := by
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

end Erdos23Certificate90H8
