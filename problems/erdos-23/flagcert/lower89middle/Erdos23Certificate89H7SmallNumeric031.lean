import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B31 : Matrix 7 := Erd23Core.matrix 7 0x8408b

def tags31_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (1, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [1, 2]), (0, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (1, [4, 5]), (1, [4, 6]), (0, [5, 6])]

def tags31_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [0, 1, 3]), (3, [1, 0, 4]), (1, [0, 1, 5]), (1, [0, 1, 6]), (3, [0, 2, 3]), (1, [0, 2, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 3, 4]), (1, [0, 3, 5]), (1, [0, 3, 6]), (1, [4, 5, 0]), (1, [4, 6, 0]), (0, [0, 5, 6]), (0, [1, 2, 3]), (1, [1, 4, 2]), (0, [1, 2, 5]), (0, [1, 2, 6]), (1, [1, 4, 3]), (0, [1, 3, 5]), (0, [1, 3, 6]), (3, [4, 1, 5]), (3, [4, 1, 6]), (0, [1, 5, 6]), (0, [2, 3, 4]), (0, [2, 3, 5]), (0, [2, 3, 6]), (1, [4, 5, 2]), (1, [4, 6, 2]), (0, [2, 5, 6]), (1, [4, 5, 3]), (1, [4, 6, 3]), (0, [3, 5, 6]), (3, [4, 5, 6])]

theorem value29_31 : score29 B31 tags31_3 = (-546247199759115275116903468800) := by
  decide +kernel

theorem value37_31 : score37 B31 tags31_3 = (-12797968942759527176693670950400) := by
  decide +kernel

theorem value48_31 : score48 B31 tags31_3 = (-2405486790883135818046871020800) := by
  decide +kernel

theorem value49_31 : score49 B31 tags31_2 = (-141062162741924619086004960000) := by
  decide +kernel

theorem value51_31 : score51 B31 tags31_2 = (904937806636961228831105683200) := by
  decide +kernel

end Erdos23Certificate89H7Small
