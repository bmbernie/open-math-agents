import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B80 : Matrix 7 := Erd23Core.matrix 7 0x34873

def tags80_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (1, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (1, [1, 5]), (1, [1, 6]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (1, [2, 6]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (1, [4, 5]), (0, [4, 6]), (0, [5, 6])]

def tags80_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [0, 1, 4]), (3, [1, 0, 5]), (3, [1, 0, 6]), (3, [2, 0, 3]), (3, [0, 2, 4]), (1, [0, 2, 5]), (3, [2, 0, 6]), (1, [0, 4, 3]), (0, [0, 3, 5]), (0, [0, 3, 6]), (3, [4, 0, 5]), (1, [0, 4, 6]), (0, [0, 5, 6]), (3, [3, 1, 2]), (0, [1, 2, 4]), (1, [1, 5, 2]), (3, [6, 1, 2]), (1, [1, 3, 4]), (3, [1, 3, 5]), (3, [1, 3, 6]), (3, [5, 1, 4]), (1, [1, 6, 4]), (3, [1, 5, 6]), (1, [2, 3, 4]), (1, [2, 3, 5]), (3, [2, 3, 6]), (1, [4, 5, 2]), (1, [2, 6, 4]), (1, [2, 6, 5]), (1, [4, 5, 3]), (0, [3, 4, 6]), (0, [3, 5, 6]), (1, [4, 5, 6])]

theorem value29_80 : score29 B80 tags80_3 = (-569456733647010245796017596800) := by
  decide +kernel

theorem value37_80 : score37 B80 tags80_3 = (-4305494841929612702251206480000) := by
  decide +kernel

theorem value48_80 : score48 B80 tags80_3 = (4553605954493032397786717337600) := by
  decide +kernel

theorem value49_80 : score49 B80 tags80_2 = (-994431140146690074512693856000) := by
  decide +kernel

theorem value51_80 : score51 B80 tags80_2 = (-378218023342934118671797747200) := by
  decide +kernel

end Erdos23Certificate89H7Small
