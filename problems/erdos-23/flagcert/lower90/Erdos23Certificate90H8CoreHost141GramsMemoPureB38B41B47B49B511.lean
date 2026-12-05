import Erdos23Certificate90H8CoreHost141Tags
import Erdos23Certificate90H8CoreQuad44Data
import Erdos23Certificate90H8CoreQuad48Data
import Erdos23Certificate90H8CoreHalf46Data
import Erdos23Certificate90H8CoreBoost41Data
import Erdos23Certificate90H8CoreBoost38Data
import Erdos23Certificate90H8CoreBoost51Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erd23Core

theorem halfNumber141_44 : quadFast44 host141 tags141_2 = -52462743596736914105007150469939200 := by
  decide +kernel

theorem halfNumber141_48 : quadFast48 host141 tags141_3 = -4360571519734164085114150830643200 := by
  decide +kernel

theorem halfNumber141_46 : halfFast46 host141 tags141_4 = 651649895180349784433283374648156160 := by
  decide +kernel

theorem halfNumber141_41 : boostFast41 host141 tags141_4 = -1102051271511587496964959248245217280 := by
  decide +kernel

theorem halfNumber141_38 : boostFast38 host141 tags141_4 = 215171390963883671836337327923814400 := by
  decide +kernel

theorem halfNumber141_51 : boostFast51 host141 tags141_4 = 24963611416211305698233606020085760 := by
  decide +kernel

end Erdos23Certificate90H8Core
