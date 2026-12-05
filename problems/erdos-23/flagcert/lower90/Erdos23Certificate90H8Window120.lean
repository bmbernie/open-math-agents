import Erdos23Certificate90H8HostBundle120
import Erdos23Certificate90H8HostBundle125
import Erdos23Certificate90H8HostBundle130

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erdos23Enumeration

theorem checkedWindow120 (i : Fin 15) :
    score (matrix 8 (FlagHosts8.masks8[120+i.val]?.getD 0)) < 0 := by
  fin_cases i
  · exact checked120
  · exact checked121
  · exact checked122
  · exact checked123
  · exact checked124
  · exact checked125
  · exact checked126
  · exact checked127
  · exact checked128
  · exact checked129
  · exact checked130
  · exact checked131
  · exact checked132
  · exact checked133
  · exact checked134

end Erdos23Certificate90H8
