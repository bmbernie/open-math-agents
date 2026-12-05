import Erdos23Certificate90H8HostBundle075
import Erdos23Certificate90H8HostBundle080
import Erdos23Certificate90H8HostBundle085

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erdos23Enumeration

theorem checkedWindow75 (i : Fin 15) :
    score (matrix 8 (FlagHosts8.masks8[75+i.val]?.getD 0)) < 0 := by
  fin_cases i
  · exact checked75
  · exact checked76
  · exact checked77
  · exact checked78
  · exact checked79
  · exact checked80
  · exact checked81
  · exact checked82
  · exact checked83
  · exact checked84
  · exact checked85
  · exact checked86
  · exact checked87
  · exact checked88
  · exact checked89

end Erdos23Certificate90H8
