import Erdos23Certificate90H8HostBundle330
import Erdos23Certificate90H8HostBundle335
import Erdos23Certificate90H8HostBundle340

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erdos23Enumeration

theorem checkedWindow330 (i : Fin 15) :
    score (matrix 8 (FlagHosts8.masks8[330+i.val]?.getD 0)) < 0 := by
  fin_cases i
  · exact checked330
  · exact checked331
  · exact checked332
  · exact checked333
  · exact checked334
  · exact checked335
  · exact checked336
  · exact checked337
  · exact checked338
  · exact checked339
  · exact checked340
  · exact checked341
  · exact checked342
  · exact checked343
  · exact checked344

end Erdos23Certificate90H8
