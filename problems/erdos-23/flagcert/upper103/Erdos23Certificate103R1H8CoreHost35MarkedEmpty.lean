import Erdos23Certificate103R1H8CoreData
import Erdos23Certificate103R1H8CorePadding
import Erdos23Certificate103R1H8MarkedEmpty

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

open Erdos23Enumeration
private theorem markedValue : Erdos23Certificate103R1H8.markedEmptyScore host35 = -10842594614208000000000000 := by decide +kernel

theorem value35_4 : b4 host35 = -10842594614208000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock4 host35).symm.trans ((Erdos23Certificate103R1H8.markedEmptyScore_eq host35).trans markedValue)

end Erdos23Certificate103R1H8Core
