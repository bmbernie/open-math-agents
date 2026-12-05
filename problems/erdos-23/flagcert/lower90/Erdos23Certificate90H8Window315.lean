import Erdos23Certificate90H8HostBundle315
import Erdos23Certificate90H8HostBundle320
import Erdos23Certificate90H8HostBundle325

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erdos23Enumeration

theorem checkedWindow315 (i : Fin 15) :
    score (matrix 8 (FlagHosts8.masks8[315+i.val]?.getD 0)) < 0 := by
  fin_cases i
  · exact checked315
  · exact checked316
  · exact checked317
  · exact checked318
  · exact checked319
  · exact checked320
  · exact checked321
  · exact checked322
  · exact checked323
  · exact checked324
  · exact checked325
  · exact checked326
  · exact checked327
  · exact checked328
  · exact checked329

end Erdos23Certificate90H8
