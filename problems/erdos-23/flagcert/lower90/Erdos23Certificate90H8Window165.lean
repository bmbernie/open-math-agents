import Erdos23Certificate90H8HostBundle165
import Erdos23Certificate90H8HostBundle170
import Erdos23Certificate90H8HostBundle175

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erdos23Enumeration

theorem checkedWindow165 (i : Fin 15) :
    score (matrix 8 (FlagHosts8.masks8[165+i.val]?.getD 0)) < 0 := by
  fin_cases i
  · exact checked165
  · exact checked166
  · exact checked167
  · exact checked168
  · exact checked169
  · exact checked170
  · exact checked171
  · exact checked172
  · exact checked173
  · exact checked174
  · exact checked175
  · exact checked176
  · exact checked177
  · exact checked178
  · exact checked179

end Erdos23Certificate90H8
