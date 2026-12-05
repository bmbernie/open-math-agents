import Erdos23Certificate90H8HostBundle030
import Erdos23Certificate90H8HostBundle035
import Erdos23Certificate90H8HostBundle040

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erdos23Enumeration

theorem checkedWindow30 (i : Fin 15) :
    score (matrix 8 (FlagHosts8.masks8[30+i.val]?.getD 0)) < 0 := by
  fin_cases i
  · exact checked30
  · exact checked31
  · exact checked32
  · exact checked33
  · exact checked34
  · exact checked35
  · exact checked36
  · exact checked37
  · exact checked38
  · exact checked39
  · exact checked40
  · exact checked41
  · exact checked42
  · exact checked43
  · exact checked44

end Erdos23Certificate90H8
