import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B10 : Matrix 7 := Erd23Core.matrix 7 0x861

def tags10_2 : List (RootTag 7) := [(1, [0, 1]), (0, [0, 2]), (0, [0, 3]), (1, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [4, 5]), (0, [4, 6]), (0, [5, 6])]

def tags10_3 : List (RootTag 7) := [(1, [0, 1, 2]), (1, [0, 1, 3]), (3, [0, 1, 4]), (3, [1, 0, 5]), (1, [0, 1, 6]), (1, [2, 3, 0]), (1, [0, 4, 2]), (0, [0, 2, 5]), (0, [0, 2, 6]), (1, [0, 4, 3]), (0, [0, 3, 5]), (0, [0, 3, 6]), (1, [0, 4, 5]), (1, [0, 4, 6]), (0, [0, 5, 6]), (1, [2, 3, 1]), (0, [1, 2, 4]), (1, [1, 5, 2]), (0, [1, 2, 6]), (0, [1, 3, 4]), (1, [1, 5, 3]), (0, [1, 3, 6]), (1, [1, 5, 4]), (0, [1, 4, 6]), (1, [1, 5, 6]), (1, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (0, [2, 4, 5]), (0, [2, 4, 6]), (0, [2, 5, 6]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 5, 6]), (0, [4, 5, 6])]

theorem value29_10 : score29 B10 tags10_3 = (85170087107672567488363814400) := by
  decide +kernel

theorem value37_10 : score37 B10 tags10_3 = (-2606307482873319156802992844800) := by
  decide +kernel

theorem value48_10 : score48 B10 tags10_3 = (-1314656483899980299548200192000) := by
  decide +kernel

theorem value49_10 : score49 B10 tags10_2 = (20547522365491402567846560000) := by
  decide +kernel

theorem value51_10 : score51 B10 tags10_2 = (-143952536825986365303596985600) := by
  decide +kernel

end Erdos23Certificate89H7Small
