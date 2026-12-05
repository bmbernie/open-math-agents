import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B91 : Matrix 7 := Erd23Core.matrix 7 0x209b3

def tags91_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (1, [1, 5]), (0, [1, 6]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (1, [2, 6]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [4, 5]), (0, [4, 6]), (0, [5, 6])]

def tags91_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [1, 0, 5]), (1, [0, 1, 6]), (3, [2, 0, 3]), (3, [2, 0, 4]), (1, [0, 2, 5]), (3, [2, 0, 6]), (0, [0, 3, 4]), (0, [0, 3, 5]), (0, [0, 3, 6]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 5, 6]), (3, [3, 1, 2]), (3, [4, 1, 2]), (1, [1, 5, 2]), (1, [2, 6, 1]), (3, [1, 3, 4]), (3, [1, 3, 5]), (1, [1, 3, 6]), (3, [1, 4, 5]), (1, [1, 4, 6]), (1, [1, 5, 6]), (3, [2, 3, 4]), (1, [2, 3, 5]), (3, [2, 3, 6]), (1, [2, 4, 5]), (3, [2, 4, 6]), (1, [2, 6, 5]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 5, 6]), (0, [4, 5, 6])]

theorem value29_91 : score29 B91 tags91_3 = (-3133485887338355422746500812800) := by
  decide +kernel

theorem value37_91 : score37 B91 tags91_3 = (-7374740502620412880757501472000) := by
  decide +kernel

theorem value48_91 : score48 B91 tags91_3 = (22637280140479531558366473600) := by
  decide +kernel

theorem value49_91 : score49 B91 tags91_2 = (3057111944849027852019614304000) := by
  decide +kernel

theorem value51_91 : score51 B91 tags91_2 = (-140917035180568031122226227200) := by
  decide +kernel

end Erdos23Certificate89H7Small
