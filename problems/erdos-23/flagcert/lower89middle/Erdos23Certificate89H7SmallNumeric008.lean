import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B8 : Matrix 7 := Erd23Core.matrix 7 0x10461

def tags8_2 : List (RootTag 7) := [(1, [0, 1]), (0, [0, 2]), (0, [0, 3]), (1, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (0, [1, 5]), (1, [1, 6]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [4, 5]), (0, [4, 6]), (0, [5, 6])]

def tags8_3 : List (RootTag 7) := [(1, [0, 1, 2]), (1, [0, 1, 3]), (3, [0, 1, 4]), (3, [0, 1, 5]), (3, [1, 0, 6]), (1, [2, 3, 0]), (1, [0, 4, 2]), (1, [0, 5, 2]), (0, [0, 2, 6]), (1, [0, 4, 3]), (1, [0, 5, 3]), (0, [0, 3, 6]), (3, [0, 4, 5]), (1, [0, 4, 6]), (1, [0, 5, 6]), (1, [2, 3, 1]), (0, [1, 2, 4]), (0, [1, 2, 5]), (1, [1, 6, 2]), (0, [1, 3, 4]), (0, [1, 3, 5]), (1, [1, 6, 3]), (0, [1, 4, 5]), (1, [1, 6, 4]), (1, [1, 6, 5]), (1, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (0, [2, 4, 5]), (0, [2, 4, 6]), (0, [2, 5, 6]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 5, 6]), (0, [4, 5, 6])]

theorem value29_8 : score29 B8 tags8_3 = (582299853992409043255784342400) := by
  decide +kernel

theorem value37_8 : score37 B8 tags8_3 = (-316473811093875333032785728000) := by
  decide +kernel

theorem value48_8 : score48 B8 tags8_3 = (-1786849162559231282324639164800) := by
  decide +kernel

theorem value49_8 : score49 B8 tags8_2 = (-1160407429430324955094519920000) := by
  decide +kernel

theorem value51_8 : score51 B8 tags8_2 = (481017585317646282192459849600) := by
  decide +kernel

end Erdos23Certificate89H7Small
