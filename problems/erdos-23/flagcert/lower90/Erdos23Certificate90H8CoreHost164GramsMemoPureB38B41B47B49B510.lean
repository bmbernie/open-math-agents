import Erdos23Certificate90H8CoreHost164Tags
import Erdos23Certificate90H8CoreQuad44Data
import Erdos23Certificate90H8CoreQuad53Data
import Erdos23Certificate90H8CoreHalf50Data
import Erdos23Certificate90H8CoreBoost47Data
import Erdos23Certificate90H8CoreBoost49Data
import Erdos23Certificate90H8CoreBoost51Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erd23Core

theorem halfNumber164_44 : quadFast44 host164 tags164_2 = -12412040351192499292928383043174400 := by
  decide +kernel

theorem halfNumber164_53 : quadFast53 host164 tags164_3 = 104397421270308063371029273735987200 := by
  decide +kernel

theorem halfNumber164_50 : halfFast50 host164 tags164_4 = 714633521660141879804140476730552320 := by
  decide +kernel

theorem halfNumber164_47 : boostFast47 host164 tags164_4 = -471796543115162353142762518395002880 := by
  decide +kernel

theorem halfNumber164_49 : boostFast49 host164 tags164_4 = 836286531136980836739165935352852480 := by
  decide +kernel

theorem halfNumber164_51 : boostFast51 host164 tags164_4 = 107174600285515059951923731624673280 := by
  decide +kernel

end Erdos23Certificate90H8Core
