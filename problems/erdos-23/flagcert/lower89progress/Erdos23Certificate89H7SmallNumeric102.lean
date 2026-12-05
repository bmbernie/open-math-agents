import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B102 : Matrix 7 := Erd23Core.matrix 7 0x1825b3

def tags102_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [4, 5]), (1, [4, 6]), (1, [5, 6])]

def tags102_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (1, [0, 1, 6]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (1, [0, 2, 6]), (0, [0, 3, 4]), (3, [5, 0, 3]), (0, [0, 3, 6]), (1, [0, 5, 4]), (1, [4, 6, 0]), (3, [5, 0, 6]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (0, [1, 2, 6]), (3, [1, 3, 4]), (3, [3, 1, 5]), (1, [1, 3, 6]), (1, [1, 4, 5]), (3, [4, 1, 6]), (1, [5, 6, 1]), (3, [2, 3, 4]), (3, [3, 2, 5]), (1, [2, 3, 6]), (1, [2, 4, 5]), (3, [4, 2, 6]), (1, [5, 6, 2]), (1, [3, 5, 4]), (1, [4, 6, 3]), (3, [5, 3, 6]), (3, [6, 4, 5])]

theorem value29_102 : score29 B102 tags102_3 = (4549038942958049379227506272000) := by
  decide +kernel

theorem value37_102 : score37 B102 tags102_3 = (6562402952826984099224430873600) := by
  decide +kernel

theorem value48_102 : score48 B102 tags102_3 = (-3848420656268635862244402988800) := by
  decide +kernel

theorem value49_102 : score49 B102 tags102_2 = (-174828737595754058356086624000) := by
  decide +kernel

theorem value51_102 : score51 B102 tags102_2 = (1073287398758276665371051705600) := by
  decide +kernel

end Erdos23Certificate89H7Small
