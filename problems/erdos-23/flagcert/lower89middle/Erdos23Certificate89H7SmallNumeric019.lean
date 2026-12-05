import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B19 : Matrix 7 := Erd23Core.matrix 7 0x1044b

def tags19_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (1, [0, 3]), (1, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (0, [1, 5]), (1, [1, 6]), (0, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [4, 5]), (0, [4, 6]), (0, [5, 6])]

def tags19_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [0, 1, 3]), (3, [0, 1, 4]), (3, [0, 1, 5]), (3, [1, 0, 6]), (3, [0, 2, 3]), (3, [0, 2, 4]), (3, [0, 2, 5]), (1, [0, 2, 6]), (3, [0, 3, 4]), (3, [0, 3, 5]), (1, [0, 3, 6]), (3, [0, 4, 5]), (1, [0, 4, 6]), (1, [0, 5, 6]), (0, [1, 2, 3]), (0, [1, 2, 4]), (0, [1, 2, 5]), (1, [1, 6, 2]), (0, [1, 3, 4]), (0, [1, 3, 5]), (1, [1, 6, 3]), (0, [1, 4, 5]), (1, [1, 6, 4]), (1, [1, 6, 5]), (0, [2, 3, 4]), (0, [2, 3, 5]), (0, [2, 3, 6]), (0, [2, 4, 5]), (0, [2, 4, 6]), (0, [2, 5, 6]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 5, 6]), (0, [4, 5, 6])]

theorem value29_19 : score29 B19 tags19_3 = (4096438986398705548274405779200) := by
  decide +kernel

theorem value37_19 : score37 B19 tags19_3 = (-684112364784030758823399398400) := by
  decide +kernel

theorem value48_19 : score48 B19 tags19_3 = (2077122351783760109872132320000) := by
  decide +kernel

theorem value49_19 : score49 B19 tags19_2 = (391777028746416018898825248000) := by
  decide +kernel

theorem value51_19 : score51 B19 tags19_2 = (-916833761806787586186176505600) := by
  decide +kernel

end Erdos23Certificate89H7Small
