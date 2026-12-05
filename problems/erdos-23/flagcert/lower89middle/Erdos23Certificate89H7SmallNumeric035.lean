import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B35 : Matrix 7 := Erd23Core.matrix 7 0x2113

def tags35_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [4, 5]), (0, [4, 6]), (0, [5, 6])]

def tags35_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (1, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 2, 3]), (3, [2, 0, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (0, [0, 3, 4]), (1, [3, 5, 0]), (0, [0, 3, 6]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 5, 6]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (0, [1, 2, 6]), (1, [1, 3, 4]), (3, [3, 1, 5]), (1, [1, 3, 6]), (0, [1, 4, 5]), (0, [1, 4, 6]), (0, [1, 5, 6]), (1, [2, 4, 3]), (1, [3, 5, 2]), (0, [2, 3, 6]), (1, [2, 4, 5]), (1, [2, 4, 6]), (0, [2, 5, 6]), (1, [3, 5, 4]), (0, [3, 4, 6]), (1, [3, 5, 6]), (0, [4, 5, 6])]

theorem value29_35 : score29 B35 tags35_3 = (133560412755661979098446758400) := by
  decide +kernel

theorem value37_35 : score37 B35 tags35_3 = (797613613920120477024525657600) := by
  decide +kernel

theorem value48_35 : score48 B35 tags35_3 = (-303947401700680831595448038400) := by
  decide +kernel

theorem value49_35 : score49 B35 tags35_2 = (718563999632457588938808480000) := by
  decide +kernel

theorem value51_35 : score51 B35 tags35_2 = (-570487344476278294873378771200) := by
  decide +kernel

end Erdos23Certificate89H7Small
