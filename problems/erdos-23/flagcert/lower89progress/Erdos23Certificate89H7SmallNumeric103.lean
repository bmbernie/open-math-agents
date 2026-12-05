import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B103 : Matrix 7 := Erd23Core.matrix 7 0x65b3

def tags103_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (1, [4, 5]), (0, [4, 6]), (0, [5, 6])]

def tags103_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (1, [0, 1, 6]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (1, [0, 2, 6]), (0, [0, 3, 4]), (3, [5, 0, 3]), (0, [0, 3, 6]), (3, [5, 0, 4]), (0, [0, 4, 6]), (1, [0, 5, 6]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (0, [1, 2, 6]), (3, [1, 3, 4]), (3, [3, 1, 5]), (1, [1, 3, 6]), (3, [4, 1, 5]), (1, [1, 4, 6]), (0, [1, 5, 6]), (3, [2, 3, 4]), (3, [3, 2, 5]), (1, [2, 3, 6]), (3, [4, 2, 5]), (1, [2, 4, 6]), (0, [2, 5, 6]), (3, [5, 3, 4]), (0, [3, 4, 6]), (1, [3, 5, 6]), (1, [4, 5, 6])]

theorem value29_103 : score29 B103 tags103_3 = (0) := by
  decide +kernel

theorem value37_103 : score37 B103 tags103_3 = (-10141016633649410391290757888000) := by
  decide +kernel

theorem value48_103 : score48 B103 tags103_3 = (-4811819358461279848528184524800) := by
  decide +kernel

theorem value49_103 : score49 B103 tags103_2 = (-3576598565862796396332490080000) := by
  decide +kernel

theorem value51_103 : score51 B103 tags103_2 = (941098924376520069399921158400) := by
  decide +kernel

end Erdos23Certificate89H7Small
