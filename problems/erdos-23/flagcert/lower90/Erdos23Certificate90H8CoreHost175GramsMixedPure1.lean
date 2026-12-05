import Erdos23Certificate90H8CoreHost175Tags
import Erdos23Certificate90H8CoreQuad44Data
import Erdos23Certificate90H8CoreQuad48Data
import Erdos23Certificate90H8CoreHalf46Data
import Erdos23Certificate90H8CoreHalf49Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erd23Core

theorem halfNumber175_44 : quadFast44 host175 tags175_2 = 71123959606467430458819238492569600 := by
  decide +kernel

theorem halfNumber175_48 : quadFast48 host175 tags175_3 = 24466955049436072821879539343974400 := by
  decide +kernel

theorem halfNumber175_46 : halfFast46 host175 tags175_4 = 500351146309182465625690456954675200 := by
  decide +kernel

theorem halfNumber175_49 : halfFast49 host175 tags175_4 = 413033102550750581086618241239080960 := by
  decide +kernel

end Erdos23Certificate90H8Core
