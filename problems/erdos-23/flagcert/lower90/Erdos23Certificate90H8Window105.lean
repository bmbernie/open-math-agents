import Erdos23Certificate90H8HostBundle105
import Erdos23Certificate90H8HostBundle110
import Erdos23Certificate90H8HostBundle115

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erdos23Enumeration

theorem checkedWindow105 (i : Fin 15) :
    score (matrix 8 (FlagHosts8.masks8[105+i.val]?.getD 0)) < 0 := by
  fin_cases i
  · exact checked105
  · exact checked106
  · exact checked107
  · exact checked108
  · exact checked109
  · exact checked110
  · exact checked111
  · exact checked112
  · exact checked113
  · exact checked114
  · exact checked115
  · exact checked116
  · exact checked117
  · exact checked118
  · exact checked119

end Erdos23Certificate90H8
