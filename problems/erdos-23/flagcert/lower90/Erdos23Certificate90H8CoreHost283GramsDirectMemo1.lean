import Erdos23Certificate90H8CoreHost283Tags
import Erdos23Certificate90H8CoreQuad48Data
import Erdos23Certificate90H8CoreQuad54Data
import Erdos23Certificate90H8CoreHalf50Data
import Erdos23Certificate90H8CoreBoost51Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erd23Core

theorem number283_Grams5 : (quadFast48 host283 tags283_3 + 0) = -301243597389321184347469936918732800 := by
  decide +kernel

theorem number283_Grams10 : (quadFast54 host283 tags283_3 + 0) = -66360624908173646046120508214476800 := by
  decide +kernel

theorem number283_Grams7 : (halfFast50 host283 tags283_4 + 0) = 1173145075907925548787354477157294080 := by
  decide +kernel

theorem number283_Grams8 : (boostFast51 host283 tags283_4 + 0) = 35757290023899180271536033549834240 := by
  decide +kernel

end Erdos23Certificate90H8Core
