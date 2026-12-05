import Erdos23Certificate90H8CoreHost166Tags
import Erdos23Certificate90H8CoreQuad48Data
import Erdos23Certificate90H8CoreQuad54Data
import Erdos23Certificate90H8CoreBoost49Data
import Erdos23Certificate90H8CoreBoost47Data
import Erdos23Certificate90H8CoreBoost51Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erd23Core

theorem halfNumber166_48 : quadFast48 host166 tags166_3 = -350417189826942688162657820884377600 := by
  decide +kernel

theorem halfNumber166_54 : quadFast54 host166 tags166_3 = -25214343105923258083098970506854400 := by
  decide +kernel

theorem halfNumber166_49 : boostFast49 host166 tags166_4 = -1991066017206069077878992595733729280 := by
  decide +kernel

theorem halfNumber166_47 : boostFast47 host166 tags166_4 = 655899142849329301620311463701913600 := by
  decide +kernel

theorem halfNumber166_51 : boostFast51 host166 tags166_4 = 61927970387358905457571997872896000 := by
  decide +kernel

end Erdos23Certificate90H8Core
