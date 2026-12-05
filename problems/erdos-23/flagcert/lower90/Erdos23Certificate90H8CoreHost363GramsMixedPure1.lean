import Erdos23Certificate90H8CoreHost363Tags
import Erdos23Certificate90H8CoreQuad44Data
import Erdos23Certificate90H8CoreQuad48Data
import Erdos23Certificate90H8CoreHalf50Data
import Erdos23Certificate90H8CoreHalf49Data
import Erdos23Certificate90H8CoreHalf47Data
import Erdos23Certificate90H8CoreHalf41Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erd23Core

theorem halfNumber363_44 : quadFast44 host363 tags363_2 = 142369035796638712794936081973248000 := by
  decide +kernel

theorem halfNumber363_48 : quadFast48 host363 tags363_3 = 237100221190204807845157905849753600 := by
  decide +kernel

theorem halfNumber363_50 : halfFast50 host363 tags363_4 = -1908258992799143856814684570950696960 := by
  decide +kernel

theorem halfNumber363_49 : halfFast49 host363 tags363_4 = 136722348851287128507704764560384000 := by
  decide +kernel

theorem halfNumber363_47 : halfFast47 host363 tags363_4 = 112914264116074952898844854766878720 := by
  decide +kernel

theorem halfNumber363_41 : halfFast41 host363 tags363_4 = 1212948495461736803922471913499136000 := by
  decide +kernel

end Erdos23Certificate90H8Core
