import Erdos23Certificate90H8CoreHost360Tags
import Erdos23Certificate90H8CoreQuad44Data
import Erdos23Certificate90H8CoreQuad48Data
import Erdos23Certificate90H8CoreHalf49Data
import Erdos23Certificate90H8CoreHalf50Data
import Erdos23Certificate90H8CoreHalf38Data
import Erdos23Certificate90H8CoreHalf41Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erd23Core

theorem halfNumber360_44 : quadFast44 host360 tags360_2 = 12139945149471920839510808341708800 := by
  decide +kernel

theorem halfNumber360_48 : quadFast48 host360 tags360_3 = -105058929435436323019448708841216000 := by
  decide +kernel

theorem halfNumber360_49 : halfFast49 host360 tags360_4 = 376318965896743340566923269389516800 := by
  decide +kernel

theorem halfNumber360_50 : halfFast50 host360 tags360_4 = 309560036923249019540975159743242240 := by
  decide +kernel

theorem halfNumber360_38 : halfFast38 host360 tags360_4 = -261387389955692257912211361753231360 := by
  decide +kernel

theorem halfNumber360_41 : halfFast41 host360 tags360_4 = 577265055833799361638303061059901440 := by
  decide +kernel

end Erdos23Certificate90H8Core
