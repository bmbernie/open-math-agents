import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B63 : Matrix 7 := Erd23Core.matrix 7 0x473

def tags63_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (1, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [4, 5]), (0, [4, 6]), (0, [5, 6])]

def tags63_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [0, 1, 4]), (3, [0, 1, 5]), (1, [0, 1, 6]), (3, [2, 0, 3]), (3, [0, 2, 4]), (3, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 4, 3]), (1, [0, 5, 3]), (0, [0, 3, 6]), (3, [0, 4, 5]), (1, [0, 4, 6]), (1, [0, 5, 6]), (3, [3, 1, 2]), (0, [1, 2, 4]), (0, [1, 2, 5]), (0, [1, 2, 6]), (1, [1, 3, 4]), (1, [1, 3, 5]), (1, [1, 3, 6]), (0, [1, 4, 5]), (0, [1, 4, 6]), (0, [1, 5, 6]), (1, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (0, [2, 4, 5]), (0, [2, 4, 6]), (0, [2, 5, 6]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 5, 6]), (0, [4, 5, 6])]

theorem value29_63 : score29 B63 tags63_3 = (608618336498443976412060460800) := by
  decide +kernel

theorem value37_63 : score37 B63 tags63_3 = (-2330219429696442726992309760000) := by
  decide +kernel

theorem value48_63 : score48 B63 tags63_3 = (-540669995872733346242287526400) := by
  decide +kernel

theorem value49_63 : score49 B63 tags63_2 = (1134516552371934180647603328000) := by
  decide +kernel

theorem value51_63 : score51 B63 tags63_2 = (-749604927128252161707302284800) := by
  decide +kernel

end Erdos23Certificate89H7Small
