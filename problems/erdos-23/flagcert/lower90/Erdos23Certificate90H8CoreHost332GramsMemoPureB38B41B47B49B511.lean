import Erdos23Certificate90H8CoreHost332Tags
import Erdos23Certificate90H8CoreQuad48Data
import Erdos23Certificate90H8CoreQuad44Data
import Erdos23Certificate90H8CoreBoost51Data
import Erdos23Certificate90H8CoreBoost47Data
import Erdos23Certificate90H8CoreHalf50Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erd23Core

theorem halfNumber332_48 : quadFast48 host332 tags332_3 = 56438132030376919037075433039667200 := by
  decide +kernel

theorem halfNumber332_44 : quadFast44 host332 tags332_2 = -29764325365017000465522655759564800 := by
  decide +kernel

theorem halfNumber332_51 : boostFast51 host332 tags332_4 = 538164922151623929264858735501096960 := by
  decide +kernel

theorem halfNumber332_47 : boostFast47 host332 tags332_4 = -69262768438888703342540788620656640 := by
  decide +kernel

theorem halfNumber332_50 : halfFast50 host332 tags332_4 = -753151902418916892300234794198630400 := by
  decide +kernel

end Erdos23Certificate90H8Core
