import Erdos23Certificate90H8HostBundle390
import Erdos23Certificate90H8HostBundle395
import Erdos23Certificate90H8HostBundle400

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erdos23Enumeration

theorem checkedWindow390 (i : Fin 15) :
    score (matrix 8 (FlagHosts8.masks8[390+i.val]?.getD 0)) < 0 := by
  fin_cases i
  · exact checked390
  · exact checked391
  · exact checked392
  · exact checked393
  · exact checked394
  · exact checked395
  · exact checked396
  · exact checked397
  · exact checked398
  · exact checked399
  · exact checked400
  · exact checked401
  · exact checked402
  · exact checked403
  · exact checked404

end Erdos23Certificate90H8
