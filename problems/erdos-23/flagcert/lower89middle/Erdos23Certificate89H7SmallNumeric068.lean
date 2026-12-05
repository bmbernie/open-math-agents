import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B68 : Matrix 7 := Erd23Core.matrix 7 0x180473

def tags68_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (1, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [4, 5]), (1, [4, 6]), (1, [5, 6])]

def tags68_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [0, 1, 4]), (3, [0, 1, 5]), (1, [0, 1, 6]), (3, [2, 0, 3]), (3, [0, 2, 4]), (3, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 4, 3]), (1, [0, 5, 3]), (0, [0, 3, 6]), (3, [0, 4, 5]), (3, [4, 0, 6]), (3, [5, 0, 6]), (3, [3, 1, 2]), (0, [1, 2, 4]), (0, [1, 2, 5]), (0, [1, 2, 6]), (1, [1, 3, 4]), (1, [1, 3, 5]), (1, [1, 3, 6]), (0, [1, 4, 5]), (1, [4, 6, 1]), (1, [5, 6, 1]), (1, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (0, [2, 4, 5]), (1, [4, 6, 2]), (1, [5, 6, 2]), (0, [3, 4, 5]), (1, [4, 6, 3]), (1, [5, 6, 3]), (3, [6, 4, 5])]

theorem value29_68 : score29 B68 tags68_3 = (-3783323091440452218301355328000) := by
  decide +kernel

theorem value37_68 : score37 B68 tags68_3 = (-2265929026986596306837279500800) := by
  decide +kernel

theorem value48_68 : score48 B68 tags68_3 = (8938592852385434435896984454400) := by
  decide +kernel

theorem value49_68 : score49 B68 tags68_2 = (98341258819632629893602048000) := by
  decide +kernel

theorem value51_68 : score51 B68 tags68_2 = (-950349798302931040669052428800) := by
  decide +kernel

end Erdos23Certificate89H7Small
