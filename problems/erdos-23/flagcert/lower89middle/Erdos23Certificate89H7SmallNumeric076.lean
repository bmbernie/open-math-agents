import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B76 : Matrix 7 := Erd23Core.matrix 7 0x104073

def tags76_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (1, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (1, [4, 5]), (0, [4, 6]), (1, [5, 6])]

def tags76_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [0, 1, 4]), (1, [0, 1, 5]), (1, [0, 1, 6]), (3, [2, 0, 3]), (3, [0, 2, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 4, 3]), (0, [0, 3, 5]), (0, [0, 3, 6]), (3, [4, 0, 5]), (1, [0, 4, 6]), (1, [5, 6, 0]), (3, [3, 1, 2]), (0, [1, 2, 4]), (0, [1, 2, 5]), (0, [1, 2, 6]), (1, [1, 3, 4]), (1, [1, 3, 5]), (1, [1, 3, 6]), (1, [4, 5, 1]), (0, [1, 4, 6]), (1, [5, 6, 1]), (1, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (1, [4, 5, 2]), (0, [2, 4, 6]), (1, [5, 6, 2]), (1, [4, 5, 3]), (0, [3, 4, 6]), (1, [5, 6, 3]), (3, [5, 4, 6])]

theorem value29_76 : score29 B76 tags76_3 = (530868683900033734155571440000) := by
  decide +kernel

theorem value37_76 : score37 B76 tags76_3 = (4038824825622597323779935638400) := by
  decide +kernel

theorem value48_76 : score48 B76 tags76_3 = (2601126433509461384090614512000) := by
  decide +kernel

theorem value49_76 : score49 B76 tags76_2 = (375396343520873036489476272000) := by
  decide +kernel

theorem value51_76 : score51 B76 tags76_2 = (-495000131081337710463018384000) := by
  decide +kernel

end Erdos23Certificate89H7Small
