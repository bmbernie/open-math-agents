import Erdos23Certificate90H8HostBundle015
import Erdos23Certificate90H8HostBundle020
import Erdos23Certificate90H8HostBundle025

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erdos23Enumeration

theorem checkedWindow15 (i : Fin 15) :
    score (matrix 8 (FlagHosts8.masks8[15+i.val]?.getD 0)) < 0 := by
  fin_cases i
  · exact checked15
  · exact checked16
  · exact checked17
  · exact checked18
  · exact checked19
  · exact checked20
  · exact checked21
  · exact checked22
  · exact checked23
  · exact checked24
  · exact checked25
  · exact checked26
  · exact checked27
  · exact checked28
  · exact checked29

end Erdos23Certificate90H8
