import Erdos23Certificate90H8HostBundle255
import Erdos23Certificate90H8HostBundle260
import Erdos23Certificate90H8HostBundle265

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erdos23Enumeration

theorem checkedWindow255 (i : Fin 15) :
    score (matrix 8 (FlagHosts8.masks8[255+i.val]?.getD 0)) < 0 := by
  fin_cases i
  · exact checked255
  · exact checked256
  · exact checked257
  · exact checked258
  · exact checked259
  · exact checked260
  · exact checked261
  · exact checked262
  · exact checked263
  · exact checked264
  · exact checked265
  · exact checked266
  · exact checked267
  · exact checked268
  · exact checked269

end Erdos23Certificate90H8
