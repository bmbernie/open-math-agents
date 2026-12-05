import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B27 : Matrix 7 := Erd23Core.matrix 7 0x108b

def tags27_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (1, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [1, 2]), (0, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [2, 3]), (0, [2, 4]), (1, [2, 5]), (0, [2, 6]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [4, 5]), (0, [4, 6]), (0, [5, 6])]

def tags27_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [0, 1, 3]), (3, [1, 0, 4]), (1, [0, 1, 5]), (1, [0, 1, 6]), (3, [0, 2, 3]), (1, [0, 2, 4]), (3, [2, 0, 5]), (1, [0, 2, 6]), (1, [0, 3, 4]), (1, [0, 3, 5]), (1, [0, 3, 6]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 5, 6]), (0, [1, 2, 3]), (1, [1, 4, 2]), (1, [2, 5, 1]), (0, [1, 2, 6]), (1, [1, 4, 3]), (0, [1, 3, 5]), (0, [1, 3, 6]), (1, [1, 4, 5]), (1, [1, 4, 6]), (0, [1, 5, 6]), (0, [2, 3, 4]), (1, [2, 5, 3]), (0, [2, 3, 6]), (1, [2, 5, 4]), (0, [2, 4, 6]), (1, [2, 5, 6]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 5, 6]), (0, [4, 5, 6])]

theorem value29_27 : score29 B27 tags27_3 = (537155568700823823529704710400) := by
  decide +kernel

theorem value37_27 : score37 B27 tags27_3 = (351755114303051438603926579200) := by
  decide +kernel

theorem value48_27 : score48 B27 tags27_3 = (-349477996729480462804448611200) := by
  decide +kernel

theorem value49_27 : score49 B27 tags27_2 = (-284028580335698554704972624000) := by
  decide +kernel

theorem value51_27 : score51 B27 tags27_2 = (342623225465358658250333904000) := by
  decide +kernel

end Erdos23Certificate89H7Small
