import Erdos23Certificate90H8CoreHost380Tags
import Erdos23Certificate90H8CoreHalf44Data
import Erdos23Certificate90H8CoreHalf48Data
import Erdos23Certificate90H8CoreHalf50Data
import Erdos23Certificate90H8CoreHalf41Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erd23Core

theorem halfNumber380_44 : halfFast44 host380 tags380_2 = 136711835245340457545301818248396800 := by
  decide +kernel

theorem halfNumber380_48 : halfFast48 host380 tags380_3 = 209727539556819642394938886208716800 := by
  decide +kernel

theorem halfNumber380_50 : halfFast50 host380 tags380_4 = 464707911568511492985005099025776640 := by
  decide +kernel

theorem halfNumber380_41 : halfFast41 host380 tags380_4 = -143864956380714084277249020428206080 := by
  decide +kernel

end Erdos23Certificate90H8Core
