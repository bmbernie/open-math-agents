import Erdos23Certificate90H8CoreHost141Tags
import Erdos23Certificate90H8CoreQuad54Data
import Erdos23Certificate90H8CoreQuad53Data
import Erdos23Certificate90H8CoreHalf50Data
import Erdos23Certificate90H8CoreBoost49Data
import Erdos23Certificate90H8CoreBoost47Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erd23Core

theorem halfNumber141_54 : quadFast54 host141 tags141_3 = 476830195900654335810823722177331200 := by
  decide +kernel

theorem halfNumber141_53 : quadFast53 host141 tags141_3 = 92416540606789217721889298993049600 := by
  decide +kernel

theorem halfNumber141_50 : halfFast50 host141 tags141_4 = 939662025519164088883472307118080000 := by
  decide +kernel

theorem halfNumber141_49 : boostFast49 host141 tags141_4 = -317515861462353600358402649582284800 := by
  decide +kernel

theorem halfNumber141_47 : boostFast47 host141 tags141_4 = -249691549754999345403631045839759360 := by
  decide +kernel

end Erdos23Certificate90H8Core
