import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B92 : Matrix 7 := Erd23Core.matrix 7 0x1009b3

def tags92_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (1, [1, 5]), (0, [1, 6]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [4, 5]), (0, [4, 6]), (1, [5, 6])]

def tags92_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [1, 0, 5]), (1, [0, 1, 6]), (3, [2, 0, 3]), (3, [2, 0, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (0, [0, 3, 4]), (0, [0, 3, 5]), (0, [0, 3, 6]), (0, [0, 4, 5]), (0, [0, 4, 6]), (1, [5, 6, 0]), (3, [3, 1, 2]), (3, [4, 1, 2]), (1, [1, 5, 2]), (0, [1, 2, 6]), (3, [1, 3, 4]), (3, [1, 3, 5]), (1, [1, 3, 6]), (3, [1, 4, 5]), (1, [1, 4, 6]), (3, [5, 1, 6]), (3, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (1, [2, 4, 5]), (1, [2, 4, 6]), (1, [5, 6, 2]), (0, [3, 4, 5]), (0, [3, 4, 6]), (1, [5, 6, 3]), (1, [5, 6, 4])]

theorem value29_92 : score29 B92 tags92_3 = (-2805228072573916416831824112000) := by
  decide +kernel

theorem value37_92 : score37 B92 tags92_3 = (-5270020537497303195666462096000) := by
  decide +kernel

theorem value48_92 : score48 B92 tags92_3 = (5754820182510028022608865126400) := by
  decide +kernel

theorem value49_92 : score49 B92 tags92_2 = (-1496660712762998491753979088000) := by
  decide +kernel

theorem value51_92 : score51 B92 tags92_2 = (48849371297811242632919491200) := by
  decide +kernel

end Erdos23Certificate89H7Small
