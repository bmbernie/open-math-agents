import Erdos23Certificate90H8CoreHost163Tags
import Erdos23Certificate90H8CoreQuad44Data
import Erdos23Certificate90H8CoreQuad48Data
import Erdos23Certificate90H8CoreHalf50Data
import Erdos23Certificate90H8CoreBoost47Data
import Erdos23Certificate90H8CoreBoost38Data
import Erdos23Certificate90H8CoreBoost41Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erd23Core

theorem halfNumber163_44 : quadFast44 host163 tags163_2 = 14924691607966757484027765276672000 := by
  decide +kernel

theorem halfNumber163_48 : quadFast48 host163 tags163_3 = -264466999538072808350191543724083200 := by
  decide +kernel

theorem halfNumber163_50 : halfFast50 host163 tags163_4 = -603679496660268589450685905905438720 := by
  decide +kernel

theorem halfNumber163_47 : boostFast47 host163 tags163_4 = 227262266954907104202858913997721600 := by
  decide +kernel

theorem halfNumber163_38 : boostFast38 host163 tags163_4 = -97750043039417606332565596488990720 := by
  decide +kernel

theorem halfNumber163_41 : boostFast41 host163 tags163_4 = -1401480868566810703747537675059517440 := by
  decide +kernel

end Erdos23Certificate90H8Core
