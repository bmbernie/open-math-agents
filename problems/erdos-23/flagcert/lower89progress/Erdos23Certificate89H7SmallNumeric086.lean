import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B86 : Matrix 7 := Erd23Core.matrix 7 0x105b3

def tags86_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (1, [1, 6]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [4, 5]), (0, [4, 6]), (0, [5, 6])]

def tags86_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (3, [1, 0, 6]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (1, [0, 2, 6]), (0, [0, 3, 4]), (1, [0, 5, 3]), (0, [0, 3, 6]), (1, [0, 5, 4]), (0, [0, 4, 6]), (1, [0, 5, 6]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (1, [1, 6, 2]), (3, [1, 3, 4]), (1, [1, 3, 5]), (3, [1, 3, 6]), (1, [1, 4, 5]), (3, [1, 4, 6]), (1, [1, 6, 5]), (3, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (1, [2, 4, 5]), (1, [2, 4, 6]), (0, [2, 5, 6]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 5, 6]), (0, [4, 5, 6])]

theorem value29_86 : score29 B86 tags86_3 = (-651921960820186200393346204800) := by
  decide +kernel

theorem value37_86 : score37 B86 tags86_3 = (1695320945780467181287047552000) := by
  decide +kernel

theorem value48_86 : score48 B86 tags86_3 = (-585356277557445131501876851200) := by
  decide +kernel

theorem value49_86 : score49 B86 tags86_2 = (-257065872686820662942141280000) := by
  decide +kernel

theorem value51_86 : score51 B86 tags86_2 = (-24944303646753456864689683200) := by
  decide +kernel

end Erdos23Certificate89H7Small
