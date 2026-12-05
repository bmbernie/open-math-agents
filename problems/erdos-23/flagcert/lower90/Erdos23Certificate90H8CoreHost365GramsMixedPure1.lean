import Erdos23Certificate90H8CoreHost365Tags
import Erdos23Certificate90H8CoreQuad44Data
import Erdos23Certificate90H8CoreQuad48Data
import Erdos23Certificate90H8CoreHalf50Data
import Erdos23Certificate90H8CoreHalf47Data
import Erdos23Certificate90H8CoreHalf49Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erd23Core

theorem halfNumber365_44 : quadFast44 host365 tags365_2 = 52902577416054687446969679377203200 := by
  decide +kernel

theorem halfNumber365_48 : quadFast48 host365 tags365_3 = 66438674731838136186572064531148800 := by
  decide +kernel

theorem halfNumber365_50 : halfFast50 host365 tags365_4 = -2107819803806975396150627742450892800 := by
  decide +kernel

theorem halfNumber365_47 : halfFast47 host365 tags365_4 = -410739315781325118369595041201684480 := by
  decide +kernel

theorem halfNumber365_49 : halfFast49 host365 tags365_4 = 43584065496491832875899673177702400 := by
  decide +kernel

end Erdos23Certificate90H8Core
