import Erdos23Certificate90H8CoreHost359Tags
import Erdos23Certificate90H8CoreQuad44Data
import Erdos23Certificate90H8CoreQuad48Data
import Erdos23Certificate90H8CoreHalf49Data
import Erdos23Certificate90H8CoreHalf50Data
import Erdos23Certificate90H8CoreHalf51Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erd23Core

theorem halfNumber359_44 : quadFast44 host359 tags359_2 = 67873775459703871353469239081369600 := by
  decide +kernel

theorem halfNumber359_48 : quadFast48 host359 tags359_3 = 186330446751211970562402008716339200 := by
  decide +kernel

theorem halfNumber359_49 : halfFast49 host359 tags359_4 = -401773656995370152481696601926574080 := by
  decide +kernel

theorem halfNumber359_50 : halfFast50 host359 tags359_4 = 703778149588479272478020746621992960 := by
  decide +kernel

theorem halfNumber359_51 : halfFast51 host359 tags359_4 = -90891152539029586730163518340679680 := by
  decide +kernel

end Erdos23Certificate90H8Core
