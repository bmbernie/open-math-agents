import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B60 : Matrix 7 := Erd23Core.matrix 7 0xc033

def tags60_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (1, [0, 6]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (1, [4, 5]), (0, [4, 6]), (0, [5, 6])]

def tags60_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (1, [0, 1, 5]), (3, [0, 1, 6]), (3, [2, 0, 3]), (1, [0, 2, 4]), (1, [0, 2, 5]), (3, [0, 2, 6]), (0, [0, 3, 4]), (0, [0, 3, 5]), (1, [0, 6, 3]), (1, [4, 5, 0]), (1, [0, 6, 4]), (1, [0, 6, 5]), (3, [3, 1, 2]), (0, [1, 2, 4]), (0, [1, 2, 5]), (0, [1, 2, 6]), (1, [1, 3, 4]), (1, [1, 3, 5]), (1, [1, 3, 6]), (1, [4, 5, 1]), (0, [1, 4, 6]), (0, [1, 5, 6]), (1, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (1, [4, 5, 2]), (0, [2, 4, 6]), (0, [2, 5, 6]), (1, [4, 5, 3]), (0, [3, 4, 6]), (0, [3, 5, 6]), (1, [4, 5, 6])]

theorem value29_60 : score29 B60 tags60_3 = (84192641439810050489632012800) := by
  decide +kernel

theorem value37_60 : score37 B60 tags60_3 = (-3559260998376929231346950035200) := by
  decide +kernel

theorem value48_60 : score48 B60 tags60_3 = (536815915157538973136319955200) := by
  decide +kernel

theorem value49_60 : score49 B60 tags60_2 = (149072978754499238857723536000) := by
  decide +kernel

theorem value51_60 : score51 B60 tags60_2 = (-110351921304740136546812918400) := by
  decide +kernel

end Erdos23Certificate89H7Small
