import Erdos23Certificate90H8CoreHost174Tags
import Erdos23Certificate90H8CoreQuad44Data
import Erdos23Certificate90H8CoreQuad53Data
import Erdos23Certificate90H8CoreHalf50Data
import Erdos23Certificate90H8CoreHalf49Data
import Erdos23Certificate90H8CoreHalf47Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erd23Core

theorem halfNumber174_44 : quadFast44 host174 tags174_2 = 136076798990693260410714036633600 := by
  decide +kernel

theorem halfNumber174_53 : quadFast53 host174 tags174_3 = 149159441596549392178691877683712000 := by
  decide +kernel

theorem halfNumber174_50 : halfFast50 host174 tags174_4 = 1501146419258779658337632711830732800 := by
  decide +kernel

theorem halfNumber174_49 : halfFast49 host174 tags174_4 = -1137912182514223701371496466804776960 := by
  decide +kernel

theorem halfNumber174_47 : halfFast47 host174 tags174_4 = 239873062601386563932022821939712000 := by
  decide +kernel

end Erdos23Certificate90H8Core
