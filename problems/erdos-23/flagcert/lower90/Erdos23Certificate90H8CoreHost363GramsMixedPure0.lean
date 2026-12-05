import Erdos23Certificate90H8CoreHost363Tags
import Erdos23Certificate90H8CoreQuad54Data
import Erdos23Certificate90H8CoreQuad53Data
import Erdos23Certificate90H8CoreHalf46Data
import Erdos23Certificate90H8CoreHalf38Data
import Erdos23Certificate90H8CoreHalf51Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erd23Core

theorem halfNumber363_54 : quadFast54 host363 tags363_3 = -106836652476253197142036435736985600 := by
  decide +kernel

theorem halfNumber363_53 : quadFast53 host363 tags363_3 = -266583758678367747581666508729753600 := by
  decide +kernel

theorem halfNumber363_46 : halfFast46 host363 tags363_4 = -374499947586474841165843102476779520 := by
  decide +kernel

theorem halfNumber363_38 : halfFast38 host363 tags363_4 = -1973393117768520770569869719084359680 := by
  decide +kernel

theorem halfNumber363_51 : halfFast51 host363 tags363_4 = -292169315134551655524610458107289600 := by
  decide +kernel

end Erdos23Certificate90H8Core
