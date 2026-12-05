import Erdos23Certificate90H8HostBundle210
import Erdos23Certificate90H8HostBundle215
import Erdos23Certificate90H8HostBundle220

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erdos23Enumeration

theorem checkedWindow210 (i : Fin 15) :
    score (matrix 8 (FlagHosts8.masks8[210+i.val]?.getD 0)) < 0 := by
  fin_cases i
  · exact checked210
  · exact checked211
  · exact checked212
  · exact checked213
  · exact checked214
  · exact checked215
  · exact checked216
  · exact checked217
  · exact checked218
  · exact checked219
  · exact checked220
  · exact checked221
  · exact checked222
  · exact checked223
  · exact checked224

end Erdos23Certificate90H8
