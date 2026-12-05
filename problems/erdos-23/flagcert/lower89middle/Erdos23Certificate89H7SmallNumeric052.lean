import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B52 : Matrix 7 := Erd23Core.matrix 7 0x11b13

def tags52_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (1, [1, 5]), (1, [1, 6]), (0, [2, 3]), (1, [2, 4]), (1, [2, 5]), (0, [2, 6]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [4, 5]), (0, [4, 6]), (0, [5, 6])]

def tags52_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [1, 0, 5]), (3, [1, 0, 6]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (1, [0, 2, 6]), (1, [3, 4, 0]), (0, [0, 3, 5]), (0, [0, 3, 6]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 5, 6]), (1, [1, 3, 2]), (1, [2, 4, 1]), (3, [5, 1, 2]), (1, [1, 6, 2]), (3, [3, 1, 4]), (3, [1, 3, 5]), (3, [1, 3, 6]), (1, [1, 5, 4]), (1, [1, 6, 4]), (3, [1, 5, 6]), (3, [4, 2, 3]), (1, [2, 5, 3]), (0, [2, 3, 6]), (3, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 5, 6]), (1, [3, 4, 5]), (1, [3, 4, 6]), (0, [3, 5, 6]), (0, [4, 5, 6])]

theorem value29_52 : score29 B52 tags52_3 = (-1950614103691281371119535404800) := by
  decide +kernel

theorem value37_52 : score37 B52 tags52_3 = (-712440556809551597355047596800) := by
  decide +kernel

theorem value48_52 : score48 B52 tags52_3 = (2431814978268489162424412198400) := by
  decide +kernel

theorem value49_52 : score49 B52 tags52_2 = (326333420805437748291969072000) := by
  decide +kernel

theorem value51_52 : score51 B52 tags52_2 = (-278848234550177261545654108800) := by
  decide +kernel

end Erdos23Certificate89H7Small
