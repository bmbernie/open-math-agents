import Erdos23Certificate103R1H8CoreData
import Erdos23Certificate103R1H8CorePadding
import Erdos23Certificate103R1H8MarkedEmpty

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

open Erdos23Enumeration
private theorem markedValue : Erdos23Certificate103R1H8.markedEmptyScore host14 = -1056281956800000000000000 := by decide +kernel

theorem value14_4 : b4 host14 = -1056281956800000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock4 host14).symm.trans ((Erdos23Certificate103R1H8.markedEmptyScore_eq host14).trans markedValue)

end Erdos23Certificate103R1H8Core
