import Erdos23Certificate90H8HostBundle300
import Erdos23Certificate90H8HostBundle305
import Erdos23Certificate90H8HostBundle310

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erdos23Enumeration

theorem checkedWindow300 (i : Fin 15) :
    score (matrix 8 (FlagHosts8.masks8[300+i.val]?.getD 0)) < 0 := by
  fin_cases i
  · exact checked300
  · exact checked301
  · exact checked302
  · exact checked303
  · exact checked304
  · exact checked305
  · exact checked306
  · exact checked307
  · exact checked308
  · exact checked309
  · exact checked310
  · exact checked311
  · exact checked312
  · exact checked313
  · exact checked314

end Erdos23Certificate90H8
