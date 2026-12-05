import Erdos23Certificate90H8CoreHost362Tags
import Erdos23Certificate90H8CoreQuad44Data
import Erdos23Certificate90H8CoreQuad48Data
import Erdos23Certificate90H8CoreHalf50Data
import Erdos23Certificate90H8CoreHalf47Data
import Erdos23Certificate90H8CoreHalf49Data
import Erdos23Certificate90H8CoreHalf41Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erd23Core

theorem halfNumber362_44 : quadFast44 host362 tags362_2 = 58761648076393448307495326298931200 := by
  decide +kernel

theorem halfNumber362_48 : quadFast48 host362 tags362_3 = 86479422274401176540352570277478400 := by
  decide +kernel

theorem halfNumber362_50 : halfFast50 host362 tags362_4 = 1290019995956365820209071998936432640 := by
  decide +kernel

theorem halfNumber362_47 : halfFast47 host362 tags362_4 = -343980436742170513790992658604195840 := by
  decide +kernel

theorem halfNumber362_49 : halfFast49 host362 tags362_4 = 633605611305319840275199625684459520 := by
  decide +kernel

theorem halfNumber362_41 : halfFast41 host362 tags362_4 = 304201226555483503392483646412759040 := by
  decide +kernel

end Erdos23Certificate90H8Core
