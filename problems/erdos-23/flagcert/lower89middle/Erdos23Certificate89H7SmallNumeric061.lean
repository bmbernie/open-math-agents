import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B61 : Matrix 7 := Erd23Core.matrix 7 0x84033

def tags61_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (1, [4, 5]), (1, [4, 6]), (0, [5, 6])]

def tags61_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (1, [0, 1, 5]), (1, [0, 1, 6]), (3, [2, 0, 3]), (1, [0, 2, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (0, [0, 3, 4]), (0, [0, 3, 5]), (0, [0, 3, 6]), (1, [4, 5, 0]), (1, [4, 6, 0]), (0, [0, 5, 6]), (3, [3, 1, 2]), (0, [1, 2, 4]), (0, [1, 2, 5]), (0, [1, 2, 6]), (1, [1, 3, 4]), (1, [1, 3, 5]), (1, [1, 3, 6]), (1, [4, 5, 1]), (1, [4, 6, 1]), (0, [1, 5, 6]), (1, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (1, [4, 5, 2]), (1, [4, 6, 2]), (0, [2, 5, 6]), (1, [4, 5, 3]), (1, [4, 6, 3]), (0, [3, 5, 6]), (3, [4, 5, 6])]

theorem value29_61 : score29 B61 tags61_3 = (0) := by
  decide +kernel

theorem value37_61 : score37 B61 tags61_3 = (189713400054409370480539968000) := by
  decide +kernel

theorem value48_61 : score48 B61 tags61_3 = (987216717219122139068317152000) := by
  decide +kernel

theorem value49_61 : score49 B61 tags61_2 = (1182371764198722154029270144000) := by
  decide +kernel

theorem value51_61 : score51 B61 tags61_2 = (-717699184921811937325201459200) := by
  decide +kernel

end Erdos23Certificate89H7Small
