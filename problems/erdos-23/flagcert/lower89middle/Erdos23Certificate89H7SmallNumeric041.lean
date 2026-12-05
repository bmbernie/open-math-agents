import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B41 : Matrix 7 := Erd23Core.matrix 7 0x66113

def tags41_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (1, [2, 6]), (0, [3, 4]), (1, [3, 5]), (1, [3, 6]), (1, [4, 5]), (0, [4, 6]), (0, [5, 6])]

def tags41_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (1, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 2, 3]), (3, [2, 0, 4]), (1, [0, 2, 5]), (3, [2, 0, 6]), (0, [0, 3, 4]), (1, [3, 5, 0]), (1, [3, 6, 0]), (1, [4, 5, 0]), (0, [0, 4, 6]), (0, [0, 5, 6]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (1, [2, 6, 1]), (1, [1, 3, 4]), (3, [3, 1, 5]), (3, [3, 1, 6]), (1, [4, 5, 1]), (0, [1, 4, 6]), (0, [1, 5, 6]), (1, [2, 4, 3]), (1, [3, 5, 2]), (3, [6, 2, 3]), (3, [4, 2, 5]), (3, [2, 4, 6]), (1, [2, 6, 5]), (3, [5, 3, 4]), (1, [3, 6, 4]), (3, [3, 5, 6]), (1, [4, 5, 6])]

theorem value29_41 : score29 B41 tags41_3 = (-1874310018779445781728658464000) := by
  decide +kernel

theorem value37_41 : score37 B41 tags41_3 = (-1836535505746707289983439411200) := by
  decide +kernel

theorem value48_41 : score48 B41 tags41_3 = (-3150697587703165960655077344000) := by
  decide +kernel

theorem value49_41 : score49 B41 tags41_2 = (-130712029925753343192779808000) := by
  decide +kernel

theorem value51_41 : score51 B41 tags41_2 = (-293724660036963912395546476800) := by
  decide +kernel

end Erdos23Certificate89H7Small
