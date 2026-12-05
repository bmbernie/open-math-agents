import Erdos23Certificate90H8HostBundle375
import Erdos23Certificate90H8HostBundle380
import Erdos23Certificate90H8HostBundle385

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erdos23Enumeration

theorem checkedWindow375 (i : Fin 15) :
    score (matrix 8 (FlagHosts8.masks8[375+i.val]?.getD 0)) < 0 := by
  fin_cases i
  · exact checked375
  · exact checked376
  · exact checked377
  · exact checked378
  · exact checked379
  · exact checked380
  · exact checked381
  · exact checked382
  · exact checked383
  · exact checked384
  · exact checked385
  · exact checked386
  · exact checked387
  · exact checked388
  · exact checked389

end Erdos23Certificate90H8
