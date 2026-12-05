import Erdos23Certificate90H8Host0
import Erdos23Certificate90H8HostBundle000
import Erdos23Certificate90H8HostBundle005
import Erdos23Certificate90H8HostBundle010

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erdos23Enumeration

theorem checkedWindow0 (i : Fin 15) :
    score (matrix 8 (FlagHosts8.masks8[0+i.val]?.getD 0)) < 0 := by
  fin_cases i
  · exact checked0
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4
  · exact checked5
  · exact checked6
  · exact checked7
  · exact checked8
  · exact checked9
  · exact checked10
  · exact checked11
  · exact checked12
  · exact checked13
  · exact checked14

end Erdos23Certificate90H8
