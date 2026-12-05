import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B29 : Matrix 7 := Erd23Core.matrix 7 0x8108b

def tags29_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (1, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [1, 2]), (0, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [2, 3]), (0, [2, 4]), (1, [2, 5]), (0, [2, 6]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [4, 5]), (1, [4, 6]), (0, [5, 6])]

def tags29_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [0, 1, 3]), (3, [1, 0, 4]), (1, [0, 1, 5]), (1, [0, 1, 6]), (3, [0, 2, 3]), (1, [0, 2, 4]), (3, [2, 0, 5]), (1, [0, 2, 6]), (1, [0, 3, 4]), (1, [0, 3, 5]), (1, [0, 3, 6]), (0, [0, 4, 5]), (1, [4, 6, 0]), (0, [0, 5, 6]), (0, [1, 2, 3]), (1, [1, 4, 2]), (1, [2, 5, 1]), (0, [1, 2, 6]), (1, [1, 4, 3]), (0, [1, 3, 5]), (0, [1, 3, 6]), (1, [1, 4, 5]), (3, [4, 1, 6]), (0, [1, 5, 6]), (0, [2, 3, 4]), (1, [2, 5, 3]), (0, [2, 3, 6]), (1, [2, 5, 4]), (1, [4, 6, 2]), (1, [2, 5, 6]), (0, [3, 4, 5]), (1, [4, 6, 3]), (0, [3, 5, 6]), (1, [4, 6, 5])]

theorem value29_29 : score29 B29 tags29_3 = (-654141045511679354704528992000) := by
  decide +kernel

theorem value37_29 : score37 B29 tags29_3 = (1580449274097620061166790774400) := by
  decide +kernel

theorem value48_29 : score48 B29 tags29_3 = (1392456492246659127518473689600) := by
  decide +kernel

theorem value49_29 : score49 B29 tags29_2 = (3790740125291144107742352000) := by
  decide +kernel

theorem value51_29 : score51 B29 tags29_2 = (125093571170958986558433609600) := by
  decide +kernel

end Erdos23Certificate89H7Small
