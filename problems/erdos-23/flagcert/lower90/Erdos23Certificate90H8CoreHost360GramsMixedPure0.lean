import Erdos23Certificate90H8CoreHost360Tags
import Erdos23Certificate90H8CoreQuad54Data
import Erdos23Certificate90H8CoreQuad53Data
import Erdos23Certificate90H8CoreHalf46Data
import Erdos23Certificate90H8CoreHalf47Data
import Erdos23Certificate90H8CoreHalf51Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erd23Core

theorem halfNumber360_54 : quadFast54 host360 tags360_3 = -460300632193847122165937119091097600 := by
  decide +kernel

theorem halfNumber360_53 : quadFast53 host360 tags360_3 = 7069569974005930639489337706086400 := by
  decide +kernel

theorem halfNumber360_46 : halfFast46 host360 tags360_4 = 872944352195229045158773237939998720 := by
  decide +kernel

theorem halfNumber360_47 : halfFast47 host360 tags360_4 = 149742108837736201128628327050240000 := by
  decide +kernel

theorem halfNumber360_51 : halfFast51 host360 tags360_4 = -3111799032876546915063511743697920 := by
  decide +kernel

end Erdos23Certificate90H8Core
