import Erdos23Certificate90H8HostBundle405

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erdos23Enumeration

theorem checkedWindow405 (i : Fin 5) :
    score (matrix 8 (FlagHosts8.masks8[405+i.val]?.getD 0)) < 0 := by
  fin_cases i
  · exact checked405
  · exact checked406
  · exact checked407
  · exact checked408
  · exact checked409

end Erdos23Certificate90H8
