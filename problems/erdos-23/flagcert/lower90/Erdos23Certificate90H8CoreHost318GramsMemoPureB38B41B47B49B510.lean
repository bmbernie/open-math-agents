import Erdos23Certificate90H8CoreHost318Tags
import Erdos23Certificate90H8CoreQuad53Data
import Erdos23Certificate90H8CoreQuad54Data
import Erdos23Certificate90H8CoreHalf46Data
import Erdos23Certificate90H8CoreHalf50Data
import Erdos23Certificate90H8CoreBoost38Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erd23Core

theorem halfNumber318_53 : quadFast53 host318 tags318_3 = 42625308766560180934258491522508800 := by
  decide +kernel

theorem halfNumber318_54 : quadFast54 host318 tags318_3 = 12949034087289455719750091656396800 := by
  decide +kernel

theorem halfNumber318_46 : halfFast46 host318 tags318_4 = -1162726580439888281612509401450086400 := by
  decide +kernel

theorem halfNumber318_50 : halfFast50 host318 tags318_4 = -95333707713169482042286296848056320 := by
  decide +kernel

theorem halfNumber318_38 : boostFast38 host318 tags318_4 = 394181397483022604258301671733288960 := by
  decide +kernel

end Erdos23Certificate90H8Core
