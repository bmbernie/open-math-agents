import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B11 : Matrix 7 := Erd23Core.matrix 7 0x20861

def tags11_2 : List (RootTag 7) := [(1, [0, 1]), (0, [0, 2]), (0, [0, 3]), (1, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (1, [2, 6]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [4, 5]), (0, [4, 6]), (0, [5, 6])]

def tags11_3 : List (RootTag 7) := [(1, [0, 1, 2]), (1, [0, 1, 3]), (3, [0, 1, 4]), (3, [1, 0, 5]), (1, [0, 1, 6]), (1, [2, 3, 0]), (1, [0, 4, 2]), (0, [0, 2, 5]), (1, [2, 6, 0]), (1, [0, 4, 3]), (0, [0, 3, 5]), (0, [0, 3, 6]), (1, [0, 4, 5]), (1, [0, 4, 6]), (0, [0, 5, 6]), (1, [2, 3, 1]), (0, [1, 2, 4]), (1, [1, 5, 2]), (1, [2, 6, 1]), (0, [1, 3, 4]), (1, [1, 5, 3]), (0, [1, 3, 6]), (1, [1, 5, 4]), (0, [1, 4, 6]), (1, [1, 5, 6]), (1, [2, 3, 4]), (1, [2, 3, 5]), (3, [2, 3, 6]), (0, [2, 4, 5]), (1, [2, 6, 4]), (1, [2, 6, 5]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 5, 6]), (0, [4, 5, 6])]

theorem value29_11 : score29 B11 tags11_3 = (85170087107672567488363814400) := by
  decide +kernel

theorem value37_11 : score37 B11 tags11_3 = (2796734026247208897002277801600) := by
  decide +kernel

theorem value48_11 : score48 B11 tags11_3 = (60636268888534370129660284800) := by
  decide +kernel

theorem value49_11 : score49 B11 tags11_2 = (-94627861314955948089522720000) := by
  decide +kernel

theorem value51_11 : score51 B11 tags11_2 = (-101734937712938604284467488000) := by
  decide +kernel

end Erdos23Certificate89H7Small
