import Erdos23Certificate90H8CoreHost164Tags
import Erdos23Certificate90H8CoreQuad48Data
import Erdos23Certificate90H8CoreQuad54Data
import Erdos23Certificate90H8CoreHalf46Data
import Erdos23Certificate90H8CoreBoost38Data
import Erdos23Certificate90H8CoreBoost41Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erd23Core

theorem halfNumber164_48 : quadFast48 host164 tags164_3 = -242893264817793032197873775377459200 := by
  decide +kernel

theorem halfNumber164_54 : quadFast54 host164 tags164_3 = -132268394056250919856678841076940800 := by
  decide +kernel

theorem halfNumber164_46 : halfFast46 host164 tags164_4 = -244588156955556775231392609110876160 := by
  decide +kernel

theorem halfNumber164_38 : boostFast38 host164 tags164_4 = 1194705557628103329484067960787394560 := by
  decide +kernel

theorem halfNumber164_41 : boostFast41 host164 tags164_4 = -531096668022923997421688632220129280 := by
  decide +kernel

end Erdos23Certificate90H8Core
