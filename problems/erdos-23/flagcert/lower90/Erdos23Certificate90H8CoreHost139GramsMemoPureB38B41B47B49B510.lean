import Erdos23Certificate90H8CoreHost139Tags
import Erdos23Certificate90H8CoreQuad54Data
import Erdos23Certificate90H8CoreQuad53Data
import Erdos23Certificate90H8CoreHalf50Data
import Erdos23Certificate90H8CoreBoost49Data
import Erdos23Certificate90H8CoreBoost51Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erd23Core

theorem halfNumber139_54 : quadFast54 host139 tags139_3 = 225932585350380773985387663350169600 := by
  decide +kernel

theorem halfNumber139_53 : quadFast53 host139 tags139_3 = 267506649903348182601095522154854400 := by
  decide +kernel

theorem halfNumber139_50 : halfFast50 host139 tags139_4 = 568173749158166582008580642111324160 := by
  decide +kernel

theorem halfNumber139_49 : boostFast49 host139 tags139_4 = 323000121787930465590158102223912960 := by
  decide +kernel

theorem halfNumber139_51 : boostFast51 host139 tags139_4 = 38451946202012723863404681352750080 := by
  decide +kernel

end Erdos23Certificate90H8Core
