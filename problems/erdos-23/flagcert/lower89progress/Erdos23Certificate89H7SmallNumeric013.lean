import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B13 : Matrix 7 := Erd23Core.matrix 7 0x1061

def tags13_2 : List (RootTag 7) := [(1, [0, 1]), (0, [0, 2]), (0, [0, 3]), (1, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (1, [2, 3]), (0, [2, 4]), (1, [2, 5]), (0, [2, 6]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [4, 5]), (0, [4, 6]), (0, [5, 6])]

def tags13_3 : List (RootTag 7) := [(1, [0, 1, 2]), (1, [0, 1, 3]), (3, [0, 1, 4]), (1, [0, 1, 5]), (1, [0, 1, 6]), (1, [2, 3, 0]), (1, [0, 4, 2]), (1, [2, 5, 0]), (0, [0, 2, 6]), (1, [0, 4, 3]), (0, [0, 3, 5]), (0, [0, 3, 6]), (1, [0, 4, 5]), (1, [0, 4, 6]), (0, [0, 5, 6]), (1, [2, 3, 1]), (0, [1, 2, 4]), (1, [2, 5, 1]), (0, [1, 2, 6]), (0, [1, 3, 4]), (0, [1, 3, 5]), (0, [1, 3, 6]), (0, [1, 4, 5]), (0, [1, 4, 6]), (0, [1, 5, 6]), (1, [2, 3, 4]), (3, [2, 3, 5]), (1, [2, 3, 6]), (1, [2, 5, 4]), (0, [2, 4, 6]), (1, [2, 5, 6]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 5, 6]), (0, [4, 5, 6])]

theorem value29_13 : score29 B13 tags13_3 = (0) := by
  decide +kernel

theorem value37_13 : score37 B13 tags13_3 = (4594211670076096121937930816000) := by
  decide +kernel

theorem value48_13 : score48 B13 tags13_3 = (-484636867051102095767968608000) := by
  decide +kernel

theorem value49_13 : score49 B13 tags13_2 = (-32377969583054223223499712000) := by
  decide +kernel

theorem value51_13 : score51 B13 tags13_2 = (84435198226095522038258995200) := by
  decide +kernel

end Erdos23Certificate89H7Small
