import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B101 : Matrix 7 := Erd23Core.matrix 7 0x8a5b3

def tags101_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (1, [0, 6]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [4, 5]), (1, [4, 6]), (0, [5, 6])]

def tags101_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (3, [0, 1, 6]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (3, [0, 2, 6]), (0, [0, 3, 4]), (3, [5, 0, 3]), (1, [0, 6, 3]), (1, [0, 5, 4]), (3, [6, 0, 4]), (3, [0, 5, 6]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (0, [1, 2, 6]), (3, [1, 3, 4]), (3, [3, 1, 5]), (1, [1, 3, 6]), (1, [1, 4, 5]), (3, [4, 1, 6]), (0, [1, 5, 6]), (3, [2, 3, 4]), (3, [3, 2, 5]), (1, [2, 3, 6]), (1, [2, 4, 5]), (3, [4, 2, 6]), (0, [2, 5, 6]), (1, [3, 5, 4]), (1, [4, 6, 3]), (1, [3, 5, 6]), (1, [4, 6, 5])]

theorem value29_101 : score29 B101 tags101_3 = (211653619310173728672248140800) := by
  decide +kernel

theorem value37_101 : score37 B101 tags101_3 = (-1466919874599115893944248800000) := by
  decide +kernel

theorem value48_101 : score48 B101 tags101_3 = (1364520802503728593689642230400) := by
  decide +kernel

theorem value49_101 : score49 B101 tags101_2 = (-2308464093144152828934824544000) := by
  decide +kernel

theorem value51_101 : score51 B101 tags101_2 = (-93430221166540616232055104000) := by
  decide +kernel

end Erdos23Certificate89H7Small
