import Erdos23Certificate90H8HostBundle135
import Erdos23Certificate90H8HostBundle140
import Erdos23Certificate90H8HostBundle145

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erdos23Enumeration

theorem checkedWindow135 (i : Fin 15) :
    score (matrix 8 (FlagHosts8.masks8[135+i.val]?.getD 0)) < 0 := by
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

end Erdos23Certificate90H8
