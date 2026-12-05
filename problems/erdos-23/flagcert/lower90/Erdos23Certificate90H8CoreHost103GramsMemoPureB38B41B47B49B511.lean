import Erdos23Certificate90H8CoreHost103Tags
import Erdos23Certificate90H8CoreQuad44Data
import Erdos23Certificate90H8CoreQuad48Data
import Erdos23Certificate90H8CoreHalf46Data
import Erdos23Certificate90H8CoreBoost47Data
import Erdos23Certificate90H8CoreBoost51Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erd23Core

theorem halfNumber103_44 : quadFast44 host103 tags103_2 = -31519345100283505433101987794124800 := by
  decide +kernel

theorem halfNumber103_48 : quadFast48 host103 tags103_3 = -62660252907234722849202961143091200 := by
  decide +kernel

theorem halfNumber103_46 : halfFast46 host103 tags103_4 = 156318039994211126918529566468751360 := by
  decide +kernel

theorem halfNumber103_47 : boostFast47 host103 tags103_4 = 95429540872990450324624489592094720 := by
  decide +kernel

theorem halfNumber103_51 : boostFast51 host103 tags103_4 = 213613523321652634967596886952099840 := by
  decide +kernel

end Erdos23Certificate90H8Core
