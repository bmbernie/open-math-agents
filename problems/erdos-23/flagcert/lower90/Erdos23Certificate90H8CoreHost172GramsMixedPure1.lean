import Erdos23Certificate90H8CoreHost172Tags
import Erdos23Certificate90H8CoreQuad44Data
import Erdos23Certificate90H8CoreQuad48Data
import Erdos23Certificate90H8CoreHalf46Data
import Erdos23Certificate90H8CoreHalf49Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erd23Core

theorem halfNumber172_44 : quadFast44 host172 tags172_2 = 2821094207970113059727869757030400 := by
  decide +kernel

theorem halfNumber172_48 : quadFast48 host172 tags172_3 = -3257556525562409754821025586790400 := by
  decide +kernel

theorem halfNumber172_46 : halfFast46 host172 tags172_4 = -191005213607033165023028727574241280 := by
  decide +kernel

theorem halfNumber172_49 : halfFast49 host172 tags172_4 = 105079194332264709894830161496002560 := by
  decide +kernel

end Erdos23Certificate90H8Core
