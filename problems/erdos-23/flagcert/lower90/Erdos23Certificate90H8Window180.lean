import Erdos23Certificate90H8HostBundle180
import Erdos23Certificate90H8HostBundle185
import Erdos23Certificate90H8HostBundle190

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erdos23Enumeration

theorem checkedWindow180 (i : Fin 15) :
    score (matrix 8 (FlagHosts8.masks8[180+i.val]?.getD 0)) < 0 := by
  fin_cases i
  · exact checked180
  · exact checked181
  · exact checked182
  · exact checked183
  · exact checked184
  · exact checked185
  · exact checked186
  · exact checked187
  · exact checked188
  · exact checked189
  · exact checked190
  · exact checked191
  · exact checked192
  · exact checked193
  · exact checked194

end Erdos23Certificate90H8
