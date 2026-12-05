import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B98 : Matrix 7 := Erd23Core.matrix 7 0x25b3

def tags98_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [4, 5]), (0, [4, 6]), (0, [5, 6])]

def tags98_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (1, [0, 1, 6]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (1, [0, 2, 6]), (0, [0, 3, 4]), (3, [5, 0, 3]), (0, [0, 3, 6]), (1, [0, 5, 4]), (0, [0, 4, 6]), (1, [0, 5, 6]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (0, [1, 2, 6]), (3, [1, 3, 4]), (3, [3, 1, 5]), (1, [1, 3, 6]), (1, [1, 4, 5]), (1, [1, 4, 6]), (0, [1, 5, 6]), (3, [2, 3, 4]), (3, [3, 2, 5]), (1, [2, 3, 6]), (1, [2, 4, 5]), (1, [2, 4, 6]), (0, [2, 5, 6]), (1, [3, 5, 4]), (0, [3, 4, 6]), (1, [3, 5, 6]), (0, [4, 5, 6])]

theorem value29_98 : score29 B98 tags98_3 = (5265521354567357936981913600) := by
  decide +kernel

theorem value37_98 : score37 B98 tags98_3 = (-9087362347661288420909726131200) := by
  decide +kernel

theorem value48_98 : score48 B98 tags98_3 = (-1479434274004193428448169350400) := by
  decide +kernel

theorem value49_98 : score49 B98 tags98_2 = (-1787116005371951967734594496000) := by
  decide +kernel

theorem value51_98 : score51 B98 tags98_2 = (552600976751182323787430361600) := by
  decide +kernel

end Erdos23Certificate89H7Small
