import Erdos23Certificate90H8CoreHost362Tags
import Erdos23Certificate90H8CoreQuad54Data
import Erdos23Certificate90H8CoreQuad53Data
import Erdos23Certificate90H8CoreHalf46Data
import Erdos23Certificate90H8CoreHalf51Data
import Erdos23Certificate90H8CoreHalf38Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erd23Core

theorem halfNumber362_54 : quadFast54 host362 tags362_3 = -96004686971212598765752371412992000 := by
  decide +kernel

theorem halfNumber362_53 : quadFast53 host362 tags362_3 = -520194514903293977435610143618457600 := by
  decide +kernel

theorem halfNumber362_46 : halfFast46 host362 tags362_4 = -223257943169455666261179391228846080 := by
  decide +kernel

theorem halfNumber362_51 : halfFast51 host362 tags362_4 = 80681780256377164492201959269068800 := by
  decide +kernel

theorem halfNumber362_38 : halfFast38 host362 tags362_4 = -193411865338465529957883867724492800 := by
  decide +kernel

end Erdos23Certificate90H8Core
