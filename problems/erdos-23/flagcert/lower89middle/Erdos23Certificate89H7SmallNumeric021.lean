import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B21 : Matrix 7 := Erd23Core.matrix 7 0x1084b

def tags21_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (1, [0, 3]), (1, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (1, [1, 5]), (1, [1, 6]), (0, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [4, 5]), (0, [4, 6]), (0, [5, 6])]

def tags21_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [0, 1, 3]), (3, [0, 1, 4]), (3, [1, 0, 5]), (3, [1, 0, 6]), (3, [0, 2, 3]), (3, [0, 2, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (3, [0, 3, 4]), (1, [0, 3, 5]), (1, [0, 3, 6]), (1, [0, 4, 5]), (1, [0, 4, 6]), (0, [0, 5, 6]), (0, [1, 2, 3]), (0, [1, 2, 4]), (1, [1, 5, 2]), (1, [1, 6, 2]), (0, [1, 3, 4]), (1, [1, 5, 3]), (1, [1, 6, 3]), (1, [1, 5, 4]), (1, [1, 6, 4]), (3, [1, 5, 6]), (0, [2, 3, 4]), (0, [2, 3, 5]), (0, [2, 3, 6]), (0, [2, 4, 5]), (0, [2, 4, 6]), (0, [2, 5, 6]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 5, 6]), (0, [4, 5, 6])]

theorem value29_21 : score29 B21 tags21_3 = (866477646463083439724407036800) := by
  decide +kernel

theorem value37_21 : score37 B21 tags21_3 = (-14877684142488239379122125094400) := by
  decide +kernel

theorem value48_21 : score48 B21 tags21_3 = (-4171730716950205635537077289600) := by
  decide +kernel

theorem value49_21 : score49 B21 tags21_2 = (-1974255458532953147576141040000) := by
  decide +kernel

theorem value51_21 : score51 B21 tags21_2 = (-296041377218255580683769782400) := by
  decide +kernel

end Erdos23Certificate89H7Small
