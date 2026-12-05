import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B17 : Matrix 7 := Erd23Core.matrix 7 0x44b

def tags17_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (1, [0, 3]), (1, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [4, 5]), (0, [4, 6]), (0, [5, 6])]

def tags17_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [0, 1, 3]), (3, [0, 1, 4]), (3, [0, 1, 5]), (1, [0, 1, 6]), (3, [0, 2, 3]), (3, [0, 2, 4]), (3, [0, 2, 5]), (1, [0, 2, 6]), (3, [0, 3, 4]), (3, [0, 3, 5]), (1, [0, 3, 6]), (3, [0, 4, 5]), (1, [0, 4, 6]), (1, [0, 5, 6]), (0, [1, 2, 3]), (0, [1, 2, 4]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 3, 4]), (0, [1, 3, 5]), (0, [1, 3, 6]), (0, [1, 4, 5]), (0, [1, 4, 6]), (0, [1, 5, 6]), (0, [2, 3, 4]), (0, [2, 3, 5]), (0, [2, 3, 6]), (0, [2, 4, 5]), (0, [2, 4, 6]), (0, [2, 5, 6]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 5, 6]), (0, [4, 5, 6])]

theorem value29_17 : score29 B17 tags17_3 = (0) := by
  decide +kernel

theorem value37_17 : score37 B17 tags17_3 = (34371376161072995587371421824000) := by
  decide +kernel

theorem value48_17 : score48 B17 tags17_3 = (1993683668599493818711017408000) := by
  decide +kernel

theorem value49_17 : score49 B17 tags17_2 = (7371682749161474449386653280000) := by
  decide +kernel

theorem value51_17 : score51 B17 tags17_2 = (-1581283319396060949363658656000) := by
  decide +kernel

end Erdos23Certificate89H7Small
