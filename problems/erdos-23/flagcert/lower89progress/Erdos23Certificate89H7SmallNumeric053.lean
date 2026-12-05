import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B53 : Matrix 7 := Erd23Core.matrix 7 0x31b13

def tags53_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (1, [1, 5]), (1, [1, 6]), (0, [2, 3]), (1, [2, 4]), (1, [2, 5]), (1, [2, 6]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [4, 5]), (0, [4, 6]), (0, [5, 6])]

def tags53_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [1, 0, 5]), (3, [1, 0, 6]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [2, 0, 6]), (1, [3, 4, 0]), (0, [0, 3, 5]), (0, [0, 3, 6]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 5, 6]), (1, [1, 3, 2]), (1, [2, 4, 1]), (3, [5, 1, 2]), (3, [6, 1, 2]), (3, [3, 1, 4]), (3, [1, 3, 5]), (3, [1, 3, 6]), (1, [1, 5, 4]), (1, [1, 6, 4]), (3, [1, 5, 6]), (3, [4, 2, 3]), (1, [2, 5, 3]), (1, [2, 6, 3]), (3, [2, 4, 5]), (3, [2, 4, 6]), (3, [2, 5, 6]), (1, [3, 4, 5]), (1, [3, 4, 6]), (0, [3, 5, 6]), (0, [4, 5, 6])]

theorem value29_53 : score29 B53 tags53_3 = (-4743667179364798752158004883200) := by
  decide +kernel

theorem value37_53 : score37 B53 tags53_3 = (-6851466903284180531361981388800) := by
  decide +kernel

theorem value48_53 : score48 B53 tags53_3 = (1011707553608543270193772780800) := by
  decide +kernel

theorem value49_53 : score49 B53 tags53_2 = (-504227422663467228318013344000) := by
  decide +kernel

theorem value51_53 : score51 B53 tags53_2 = (-172187017009335491655310156800) := by
  decide +kernel

end Erdos23Certificate89H7Small
