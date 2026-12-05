import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B65 : Matrix 7 := Erd23Core.matrix 7 0x10473

def tags65_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (1, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (1, [1, 6]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [4, 5]), (0, [4, 6]), (0, [5, 6])]

def tags65_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [0, 1, 4]), (3, [0, 1, 5]), (3, [1, 0, 6]), (3, [2, 0, 3]), (3, [0, 2, 4]), (3, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 4, 3]), (1, [0, 5, 3]), (0, [0, 3, 6]), (3, [0, 4, 5]), (1, [0, 4, 6]), (1, [0, 5, 6]), (3, [3, 1, 2]), (0, [1, 2, 4]), (0, [1, 2, 5]), (1, [1, 6, 2]), (1, [1, 3, 4]), (1, [1, 3, 5]), (3, [1, 3, 6]), (0, [1, 4, 5]), (1, [1, 6, 4]), (1, [1, 6, 5]), (1, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (0, [2, 4, 5]), (0, [2, 4, 6]), (0, [2, 5, 6]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 5, 6]), (0, [4, 5, 6])]

theorem value29_65 : score29 B65 tags65_3 = (193781598709935348902155766400) := by
  decide +kernel

theorem value37_65 : score37 B65 tags65_3 = (-3398540754362475539347082784000) := by
  decide +kernel

theorem value48_65 : score48 B65 tags65_3 = (-1926333555432157387863550156800) := by
  decide +kernel

theorem value49_65 : score49 B65 tags65_2 = (-325176794371911316670689392000) := by
  decide +kernel

theorem value51_65 : score51 B65 tags65_2 = (-557253331811653260917315952000) := by
  decide +kernel

end Erdos23Certificate89H7Small
