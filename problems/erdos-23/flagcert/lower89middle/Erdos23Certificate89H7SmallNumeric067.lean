import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B67 : Matrix 7 := Erd23Core.matrix 7 0x80473

def tags67_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (1, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [4, 5]), (1, [4, 6]), (0, [5, 6])]

def tags67_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [0, 1, 4]), (3, [0, 1, 5]), (1, [0, 1, 6]), (3, [2, 0, 3]), (3, [0, 2, 4]), (3, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 4, 3]), (1, [0, 5, 3]), (0, [0, 3, 6]), (3, [0, 4, 5]), (3, [4, 0, 6]), (1, [0, 5, 6]), (3, [3, 1, 2]), (0, [1, 2, 4]), (0, [1, 2, 5]), (0, [1, 2, 6]), (1, [1, 3, 4]), (1, [1, 3, 5]), (1, [1, 3, 6]), (0, [1, 4, 5]), (1, [4, 6, 1]), (0, [1, 5, 6]), (1, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (0, [2, 4, 5]), (1, [4, 6, 2]), (0, [2, 5, 6]), (0, [3, 4, 5]), (1, [4, 6, 3]), (0, [3, 5, 6]), (1, [4, 6, 5])]

theorem value29_67 : score29 B67 tags67_3 = (-2713029819108330554182150416000) := by
  decide +kernel

theorem value37_67 : score37 B67 tags67_3 = (-1851786567192021352597125590400) := by
  decide +kernel

theorem value48_67 : score48 B67 tags67_3 = (-135263918076422351983604745600) := by
  decide +kernel

theorem value49_67 : score49 B67 tags67_2 = (-215016694147189821938036832000) := by
  decide +kernel

theorem value51_67 : score51 B67 tags67_2 = (-607094711863225889569686604800) := by
  decide +kernel

end Erdos23Certificate89H7Small
