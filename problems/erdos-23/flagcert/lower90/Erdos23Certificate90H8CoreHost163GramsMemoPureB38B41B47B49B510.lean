import Erdos23Certificate90H8CoreHost163Tags
import Erdos23Certificate90H8CoreQuad54Data
import Erdos23Certificate90H8CoreQuad53Data
import Erdos23Certificate90H8CoreHalf46Data
import Erdos23Certificate90H8CoreBoost49Data
import Erdos23Certificate90H8CoreBoost51Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erd23Core

theorem halfNumber163_54 : quadFast54 host163 tags163_3 = -395081365741851203117449262633779200 := by
  decide +kernel

theorem halfNumber163_53 : quadFast53 host163 tags163_3 = 188770616070851506419674641874995200 := by
  decide +kernel

theorem halfNumber163_46 : halfFast46 host163 tags163_4 = -549269134574577934856571335335034880 := by
  decide +kernel

theorem halfNumber163_49 : boostFast49 host163 tags163_4 = 95122218727135145468358990005760000 := by
  decide +kernel

theorem halfNumber163_51 : boostFast51 host163 tags163_4 = -53661516664697716364208291551155200 := by
  decide +kernel

end Erdos23Certificate90H8Core
