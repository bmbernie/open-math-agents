import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B43 : Matrix 7 := Erd23Core.matrix 7 0x100313

def tags43_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [4, 5]), (0, [4, 6]), (1, [5, 6])]

def tags43_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (1, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 2, 3]), (3, [2, 0, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (1, [3, 4, 0]), (0, [0, 3, 5]), (0, [0, 3, 6]), (0, [0, 4, 5]), (0, [0, 4, 6]), (1, [5, 6, 0]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (0, [1, 2, 6]), (3, [3, 1, 4]), (1, [1, 3, 5]), (1, [1, 3, 6]), (0, [1, 4, 5]), (0, [1, 4, 6]), (1, [5, 6, 1]), (3, [4, 2, 3]), (0, [2, 3, 5]), (0, [2, 3, 6]), (1, [2, 4, 5]), (1, [2, 4, 6]), (1, [5, 6, 2]), (1, [3, 4, 5]), (1, [3, 4, 6]), (1, [5, 6, 3]), (1, [5, 6, 4])]

theorem value29_43 : score29 B43 tags43_3 = (-2555102613230177024650914432000) := by
  decide +kernel

theorem value37_43 : score37 B43 tags43_3 = (-5996671359567949331270944560000) := by
  decide +kernel

theorem value48_43 : score48 B43 tags43_3 = (-304107701451196761439179936000) := by
  decide +kernel

theorem value49_43 : score49 B43 tags43_2 = (815712715530995008499609760000) := by
  decide +kernel

theorem value51_43 : score51 B43 tags43_2 = (-1064167782133998570831101376000) := by
  decide +kernel

end Erdos23Certificate89H7Small
