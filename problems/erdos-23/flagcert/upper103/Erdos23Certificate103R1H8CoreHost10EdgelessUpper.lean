import Erdos23Certificate103R1H8CoreData
import Erdos23Certificate103R1H8CorePadding
import Erdos23Certificate103R1H8EdgelessUpper

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

open Erdos23Enumeration
private theorem footprintValue : Erdos23Certificate103R1H8.footprintUpperScore host10 = 2924119130112000000000000 := by decide +kernel

theorem value10_1 : b1 host10 = 2924119130112000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock1 host10).symm.trans ((Erdos23Certificate103R1H8.footprintUpperScore_eq host10).trans footprintValue)

end Erdos23Certificate103R1H8Core
