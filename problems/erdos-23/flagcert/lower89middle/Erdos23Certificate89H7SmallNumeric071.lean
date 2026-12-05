import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B71 : Matrix 7 := Erd23Core.matrix 7 0x80873

def tags71_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (1, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [4, 5]), (1, [4, 6]), (0, [5, 6])]

def tags71_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [0, 1, 4]), (3, [1, 0, 5]), (1, [0, 1, 6]), (3, [2, 0, 3]), (3, [0, 2, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 4, 3]), (0, [0, 3, 5]), (0, [0, 3, 6]), (1, [0, 4, 5]), (3, [4, 0, 6]), (0, [0, 5, 6]), (3, [3, 1, 2]), (0, [1, 2, 4]), (1, [1, 5, 2]), (0, [1, 2, 6]), (1, [1, 3, 4]), (3, [1, 3, 5]), (1, [1, 3, 6]), (1, [1, 5, 4]), (1, [4, 6, 1]), (1, [1, 5, 6]), (1, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (0, [2, 4, 5]), (1, [4, 6, 2]), (0, [2, 5, 6]), (0, [3, 4, 5]), (1, [4, 6, 3]), (0, [3, 5, 6]), (1, [4, 6, 5])]

theorem value29_71 : score29 B71 tags71_3 = (895355648268914974026892406400) := by
  decide +kernel

theorem value37_71 : score37 B71 tags71_3 = (-1312475001981582142722678105600) := by
  decide +kernel

theorem value48_71 : score48 B71 tags71_3 = (-553719748353381615767264025600) := by
  decide +kernel

theorem value49_71 : score49 B71 tags71_2 = (353593448509019607439445664000) := by
  decide +kernel

theorem value51_71 : score51 B71 tags71_2 = (265751188234251636228535238400) := by
  decide +kernel

end Erdos23Certificate89H7Small
