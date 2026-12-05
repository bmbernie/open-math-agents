import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B39 : Matrix 7 := Erd23Core.matrix 7 0xe113

def tags39_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (1, [0, 6]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (1, [4, 5]), (0, [4, 6]), (0, [5, 6])]

def tags39_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (1, [0, 1, 5]), (3, [0, 1, 6]), (1, [0, 2, 3]), (3, [2, 0, 4]), (1, [0, 2, 5]), (3, [0, 2, 6]), (0, [0, 3, 4]), (1, [3, 5, 0]), (1, [0, 6, 3]), (1, [4, 5, 0]), (1, [0, 6, 4]), (1, [0, 6, 5]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (0, [1, 2, 6]), (1, [1, 3, 4]), (3, [3, 1, 5]), (1, [1, 3, 6]), (1, [4, 5, 1]), (0, [1, 4, 6]), (0, [1, 5, 6]), (1, [2, 4, 3]), (1, [3, 5, 2]), (0, [2, 3, 6]), (3, [4, 2, 5]), (1, [2, 4, 6]), (0, [2, 5, 6]), (3, [5, 3, 4]), (0, [3, 4, 6]), (1, [3, 5, 6]), (1, [4, 5, 6])]

theorem value29_39 : score29 B39 tags39_3 = (32822017233349535996382547200) := by
  decide +kernel

theorem value37_39 : score37 B39 tags39_3 = (-3505036158126151133362786339200) := by
  decide +kernel

theorem value48_39 : score48 B39 tags39_3 = (-1976797969004402916669677318400) := by
  decide +kernel

theorem value49_39 : score49 B39 tags39_2 = (-864901873441944886572885168000) := by
  decide +kernel

theorem value51_39 : score51 B39 tags39_2 = (-593166541004287533644586825600) := by
  decide +kernel

end Erdos23Certificate89H7Small
