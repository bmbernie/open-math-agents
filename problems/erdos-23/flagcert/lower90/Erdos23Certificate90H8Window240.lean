import Erdos23Certificate90H8HostBundle240
import Erdos23Certificate90H8HostBundle245
import Erdos23Certificate90H8HostBundle250

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erdos23Enumeration

theorem checkedWindow240 (i : Fin 15) :
    score (matrix 8 (FlagHosts8.masks8[240+i.val]?.getD 0)) < 0 := by
  fin_cases i
  · exact checked240
  · exact checked241
  · exact checked242
  · exact checked243
  · exact checked244
  · exact checked245
  · exact checked246
  · exact checked247
  · exact checked248
  · exact checked249
  · exact checked250
  · exact checked251
  · exact checked252
  · exact checked253
  · exact checked254

end Erdos23Certificate90H8
