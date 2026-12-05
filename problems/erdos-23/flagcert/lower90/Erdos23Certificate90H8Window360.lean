import Erdos23Certificate90H8HostBundle360
import Erdos23Certificate90H8HostBundle365
import Erdos23Certificate90H8HostBundle370

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erdos23Enumeration

theorem checkedWindow360 (i : Fin 15) :
    score (matrix 8 (FlagHosts8.masks8[360+i.val]?.getD 0)) < 0 := by
  fin_cases i
  · exact checked360
  · exact checked361
  · exact checked362
  · exact checked363
  · exact checked364
  · exact checked365
  · exact checked366
  · exact checked367
  · exact checked368
  · exact checked369
  · exact checked370
  · exact checked371
  · exact checked372
  · exact checked373
  · exact checked374

end Erdos23Certificate90H8
