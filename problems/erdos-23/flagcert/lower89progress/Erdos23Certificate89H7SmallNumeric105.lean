import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B105 : Matrix 7 := Erd23Core.matrix 7 0x365b3

def tags105_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (1, [1, 6]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (1, [2, 6]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (1, [4, 5]), (0, [4, 6]), (0, [5, 6])]

def tags105_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (3, [1, 0, 6]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (3, [2, 0, 6]), (0, [0, 3, 4]), (3, [5, 0, 3]), (0, [0, 3, 6]), (3, [5, 0, 4]), (0, [0, 4, 6]), (1, [0, 5, 6]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (3, [6, 1, 2]), (3, [1, 3, 4]), (3, [3, 1, 5]), (3, [1, 3, 6]), (3, [4, 1, 5]), (3, [1, 4, 6]), (1, [1, 6, 5]), (3, [2, 3, 4]), (3, [3, 2, 5]), (3, [2, 3, 6]), (3, [4, 2, 5]), (3, [2, 4, 6]), (1, [2, 6, 5]), (3, [5, 3, 4]), (0, [3, 4, 6]), (1, [3, 5, 6]), (1, [4, 5, 6])]

theorem value29_105 : score29 B105 tags105_3 = (93181657806644425324323494400) := by
  decide +kernel

theorem value37_105 : score37 B105 tags105_3 = (-395310602731213417378328352000) := by
  decide +kernel

theorem value48_105 : score48 B105 tags105_3 = (1014728595214238917139306995200) := by
  decide +kernel

theorem value49_105 : score49 B105 tags105_2 = (-994777713074949218611301952000) := by
  decide +kernel

theorem value51_105 : score51 B105 tags105_2 = (-1417278613917930056130281875200) := by
  decide +kernel

end Erdos23Certificate89H7Small
