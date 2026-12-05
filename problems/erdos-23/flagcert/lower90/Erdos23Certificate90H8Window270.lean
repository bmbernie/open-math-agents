import Erdos23Certificate90H8HostBundle270
import Erdos23Certificate90H8HostBundle275
import Erdos23Certificate90H8HostBundle280

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erdos23Enumeration

theorem checkedWindow270 (i : Fin 15) :
    score (matrix 8 (FlagHosts8.masks8[270+i.val]?.getD 0)) < 0 := by
  fin_cases i
  · exact checked270
  · exact checked271
  · exact checked272
  · exact checked273
  · exact checked274
  · exact checked275
  · exact checked276
  · exact checked277
  · exact checked278
  · exact checked279
  · exact checked280
  · exact checked281
  · exact checked282
  · exact checked283
  · exact checked284

end Erdos23Certificate90H8
