import Erdos23Certificate90H8Dispatcher
import Erdos23Certificate90H8Reduction
import Erdos23Certificate90H8Window0
import Erdos23Certificate90H8Window15
import Erdos23Certificate90H8Window30
import Erdos23Certificate90H8Window45
import Erdos23Certificate90H8Window60
import Erdos23Certificate90H8Window75
import Erdos23Certificate90H8Window90
import Erdos23Certificate90H8Window105
import Erdos23Certificate90H8Window120
import Erdos23Certificate90H8Window135
import Erdos23Certificate90H8Window150
import Erdos23Certificate90H8Window165
import Erdos23Certificate90H8Window180
import Erdos23Certificate90H8Window195
import Erdos23Certificate90H8Window210
import Erdos23Certificate90H8Window225
import Erdos23Certificate90H8Window240
import Erdos23Certificate90H8Window255
import Erdos23Certificate90H8Window270
import Erdos23Certificate90H8Window285
import Erdos23Certificate90H8Window300
import Erdos23Certificate90H8Window315
import Erdos23Certificate90H8Window330
import Erdos23Certificate90H8Window345
import Erdos23Certificate90H8Window360
import Erdos23Certificate90H8Window375
import Erdos23Certificate90H8Window390
import Erdos23Certificate90H8Window405

namespace Erdos23Certificate90H8
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem allChecked (i : Fin FlagHosts8.masks8.size) : score (matrix 8 FlagHosts8.masks8[i.val]) < 0 := by
  exact hostChecks_of_windows checkedWindow0 checkedWindow15 checkedWindow30 checkedWindow45 checkedWindow60 checkedWindow75 checkedWindow90 checkedWindow105 checkedWindow120 checkedWindow135 checkedWindow150 checkedWindow165 checkedWindow180 checkedWindow195 checkedWindow210 checkedWindow225 checkedWindow240 checkedWindow255 checkedWindow270 checkedWindow285 checkedWindow300 checkedWindow315 checkedWindow330 checkedWindow345 checkedWindow360 checkedWindow375 checkedWindow390 checkedWindow405 i

theorem eliminates {A : AdjMatrix 25} (bad : CutObstruction 25 90 90 A) : False := by
  exact eliminates_of_hostChecks bad allChecked

end Erdos23Certificate90H8

#print axioms Erdos23Certificate90H8.eliminates
