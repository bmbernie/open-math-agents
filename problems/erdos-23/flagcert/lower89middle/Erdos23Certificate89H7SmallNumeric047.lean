import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B47 : Matrix 7 := Erd23Core.matrix 7 0x40713

def tags47_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (1, [3, 4]), (0, [3, 5]), (1, [3, 6]), (0, [4, 5]), (0, [4, 6]), (0, [5, 6])]

def tags47_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (1, [0, 2, 6]), (1, [3, 4, 0]), (1, [0, 5, 3]), (1, [3, 6, 0]), (1, [0, 5, 4]), (0, [0, 4, 6]), (1, [0, 5, 6]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (0, [1, 2, 6]), (3, [3, 1, 4]), (1, [1, 3, 5]), (3, [3, 1, 6]), (0, [1, 4, 5]), (0, [1, 4, 6]), (0, [1, 5, 6]), (3, [4, 2, 3]), (0, [2, 3, 5]), (1, [3, 6, 2]), (1, [2, 4, 5]), (1, [2, 4, 6]), (0, [2, 5, 6]), (1, [3, 4, 5]), (3, [3, 4, 6]), (1, [3, 6, 5]), (0, [4, 5, 6])]

theorem value29_47 : score29 B47 tags47_3 = (325178718279523299371892096000) := by
  decide +kernel

theorem value37_47 : score37 B47 tags47_3 = (-4220897224597142739457158489600) := by
  decide +kernel

theorem value48_47 : score48 B47 tags47_3 = (2011281538740326196841109289600) := by
  decide +kernel

theorem value49_47 : score49 B47 tags47_2 = (304404569030087604391176864000) := by
  decide +kernel

theorem value51_47 : score51 B47 tags47_2 = (333246150434043309953282284800) := by
  decide +kernel

end Erdos23Certificate89H7Small
