import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B56 : Matrix 7 := Erd23Core.matrix 7 0x61b13

def tags56_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [2, 3]), (1, [2, 4]), (1, [2, 5]), (1, [2, 6]), (1, [3, 4]), (0, [3, 5]), (1, [3, 6]), (0, [4, 5]), (0, [4, 6]), (0, [5, 6])]

def tags56_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [1, 0, 5]), (1, [0, 1, 6]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [2, 0, 6]), (1, [3, 4, 0]), (0, [0, 3, 5]), (1, [3, 6, 0]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 5, 6]), (1, [1, 3, 2]), (1, [2, 4, 1]), (3, [5, 1, 2]), (1, [2, 6, 1]), (3, [3, 1, 4]), (3, [1, 3, 5]), (3, [3, 1, 6]), (1, [1, 5, 4]), (0, [1, 4, 6]), (1, [1, 5, 6]), (3, [4, 2, 3]), (1, [2, 5, 3]), (3, [6, 2, 3]), (3, [2, 4, 5]), (3, [2, 4, 6]), (3, [2, 5, 6]), (1, [3, 4, 5]), (3, [3, 4, 6]), (1, [3, 6, 5]), (0, [4, 5, 6])]

theorem value29_56 : score29 B56 tags56_3 = (-3097934317877912358790075084800) := by
  decide +kernel

theorem value37_56 : score37 B56 tags56_3 = (-119243680173731466272969280000) := by
  decide +kernel

theorem value48_56 : score48 B56 tags56_3 = (3577811529709473056335634745600) := by
  decide +kernel

theorem value49_56 : score49 B56 tags56_2 = (171861165905397682379228640000) := by
  decide +kernel

theorem value51_56 : score51 B56 tags56_2 = (273322207423214613661141267200) := by
  decide +kernel

end Erdos23Certificate89H7Small
