import Erdos23Certificate90H8CoreHost364Tags
import Erdos23Certificate90H8CoreQuad44Data
import Erdos23Certificate90H8CoreQuad48Data
import Erdos23Certificate90H8CoreHalf46Data
import Erdos23Certificate90H8CoreHalf38Data
import Erdos23Certificate90H8CoreHalf51Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erd23Core

theorem halfNumber364_44 : quadFast44 host364 tags364_2 = 59333841744158049573880861374873600 := by
  decide +kernel

theorem halfNumber364_48 : quadFast48 host364 tags364_3 = 82285697068644117252673393431091200 := by
  decide +kernel

theorem halfNumber364_46 : halfFast46 host364 tags364_4 = 37960255969684997203320188586946560 := by
  decide +kernel

theorem halfNumber364_38 : halfFast38 host364 tags364_4 = -577025427215244353646802834751569920 := by
  decide +kernel

theorem halfNumber364_51 : halfFast51 host364 tags364_4 = -40818055785259921293679032240706560 := by
  decide +kernel

end Erdos23Certificate90H8Core
