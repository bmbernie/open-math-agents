import Erdos23Certificate90H8HostBundle150
import Erdos23Certificate90H8HostBundle155
import Erdos23Certificate90H8HostBundle160

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erdos23Enumeration

theorem checkedWindow150 (i : Fin 15) :
    score (matrix 8 (FlagHosts8.masks8[150+i.val]?.getD 0)) < 0 := by
  fin_cases i
  · exact checked150
  · exact checked151
  · exact checked152
  · exact checked153
  · exact checked154
  · exact checked155
  · exact checked156
  · exact checked157
  · exact checked158
  · exact checked159
  · exact checked160
  · exact checked161
  · exact checked162
  · exact checked163
  · exact checked164

end Erdos23Certificate90H8
