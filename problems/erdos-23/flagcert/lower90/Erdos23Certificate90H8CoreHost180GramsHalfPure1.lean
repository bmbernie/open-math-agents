import Erdos23Certificate90H8CoreHost180Tags
import Erdos23Certificate90H8CoreHalf44Data
import Erdos23Certificate90H8CoreHalf48Data
import Erdos23Certificate90H8CoreHalf46Data
import Erdos23Certificate90H8CoreHalf41Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erd23Core

theorem halfNumber180_44 : halfFast44 host180 tags180_2 = 63963579429323767447750639219507200 := by
  decide +kernel

theorem halfNumber180_48 : halfFast48 host180 tags180_3 = 160892256531787002693594011750400000 := by
  decide +kernel

theorem halfNumber180_46 : halfFast46 host180 tags180_4 = -188952859529808716856283660467118080 := by
  decide +kernel

theorem halfNumber180_41 : halfFast41 host180 tags180_4 = 233546416715292120345976980862740480 := by
  decide +kernel

end Erdos23Certificate90H8Core
