import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B36 : Matrix 7 := Erd23Core.matrix 7 0x82113

def tags36_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [4, 5]), (1, [4, 6]), (0, [5, 6])]

def tags36_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (1, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 2, 3]), (3, [2, 0, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (0, [0, 3, 4]), (1, [3, 5, 0]), (0, [0, 3, 6]), (0, [0, 4, 5]), (1, [4, 6, 0]), (0, [0, 5, 6]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (0, [1, 2, 6]), (1, [1, 3, 4]), (3, [3, 1, 5]), (1, [1, 3, 6]), (0, [1, 4, 5]), (1, [4, 6, 1]), (0, [1, 5, 6]), (1, [2, 4, 3]), (1, [3, 5, 2]), (0, [2, 3, 6]), (1, [2, 4, 5]), (3, [4, 2, 6]), (0, [2, 5, 6]), (1, [3, 5, 4]), (1, [4, 6, 3]), (1, [3, 5, 6]), (1, [4, 6, 5])]

theorem value29_36 : score29 B36 tags36_3 = (-745527067576688255874957849600) := by
  decide +kernel

theorem value37_36 : score37 B36 tags36_3 = (-219077445174408362500358400000) := by
  decide +kernel

theorem value48_36 : score48 B36 tags36_3 = (1477595734894150442332670092800) := by
  decide +kernel

theorem value49_36 : score49 B36 tags36_2 = (331211827113256034555103648000) := by
  decide +kernel

theorem value51_36 : score51 B36 tags36_2 = (-784297057549357072931607936000) := by
  decide +kernel

end Erdos23Certificate89H7Small
