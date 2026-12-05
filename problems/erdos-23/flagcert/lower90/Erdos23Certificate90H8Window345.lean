import Erdos23Certificate90H8HostBundle345
import Erdos23Certificate90H8HostBundle350
import Erdos23Certificate90H8HostBundle355

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erdos23Enumeration

theorem checkedWindow345 (i : Fin 15) :
    score (matrix 8 (FlagHosts8.masks8[345+i.val]?.getD 0)) < 0 := by
  fin_cases i
  · exact checked345
  · exact checked346
  · exact checked347
  · exact checked348
  · exact checked349
  · exact checked350
  · exact checked351
  · exact checked352
  · exact checked353
  · exact checked354
  · exact checked355
  · exact checked356
  · exact checked357
  · exact checked358
  · exact checked359

end Erdos23Certificate90H8
