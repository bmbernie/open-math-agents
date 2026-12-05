import Erdos23Certificate90H8HostBundle060
import Erdos23Certificate90H8HostBundle065
import Erdos23Certificate90H8HostBundle070

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erdos23Enumeration

theorem checkedWindow60 (i : Fin 15) :
    score (matrix 8 (FlagHosts8.masks8[60+i.val]?.getD 0)) < 0 := by
  fin_cases i
  · exact checked60
  · exact checked61
  · exact checked62
  · exact checked63
  · exact checked64
  · exact checked65
  · exact checked66
  · exact checked67
  · exact checked68
  · exact checked69
  · exact checked70
  · exact checked71
  · exact checked72
  · exact checked73
  · exact checked74

end Erdos23Certificate90H8
