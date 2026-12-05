import Erdos23Certificate90H8HostBundle045
import Erdos23Certificate90H8HostBundle050
import Erdos23Certificate90H8HostBundle055

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erdos23Enumeration

theorem checkedWindow45 (i : Fin 15) :
    score (matrix 8 (FlagHosts8.masks8[45+i.val]?.getD 0)) < 0 := by
  fin_cases i
  · exact checked45
  · exact checked46
  · exact checked47
  · exact checked48
  · exact checked49
  · exact checked50
  · exact checked51
  · exact checked52
  · exact checked53
  · exact checked54
  · exact checked55
  · exact checked56
  · exact checked57
  · exact checked58
  · exact checked59

end Erdos23Certificate90H8
