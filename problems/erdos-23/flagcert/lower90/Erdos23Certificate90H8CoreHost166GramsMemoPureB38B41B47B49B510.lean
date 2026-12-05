import Erdos23Certificate90H8CoreHost166Tags
import Erdos23Certificate90H8CoreQuad44Data
import Erdos23Certificate90H8CoreQuad53Data
import Erdos23Certificate90H8CoreHalf50Data
import Erdos23Certificate90H8CoreHalf46Data
import Erdos23Certificate90H8CoreBoost38Data
import Erdos23Certificate90H8CoreBoost41Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erd23Core

theorem halfNumber166_44 : quadFast44 host166 tags166_2 = -31405817484502475776241046832742400 := by
  decide +kernel

theorem halfNumber166_53 : quadFast53 host166 tags166_3 = -50277120400729711746421465132339200 := by
  decide +kernel

theorem halfNumber166_50 : halfFast50 host166 tags166_4 = -348420473167653178389329798565457920 := by
  decide +kernel

theorem halfNumber166_46 : halfFast46 host166 tags166_4 = -147161721120393885592027958926848000 := by
  decide +kernel

theorem halfNumber166_38 : boostFast38 host166 tags166_4 = -554444315706421488757343624115148800 := by
  decide +kernel

theorem halfNumber166_41 : boostFast41 host166 tags166_4 = -296807207252163205873678551936184320 := by
  decide +kernel

end Erdos23Certificate90H8Core
