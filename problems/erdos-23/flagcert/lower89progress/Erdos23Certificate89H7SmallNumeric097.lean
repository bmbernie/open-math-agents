import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B97 : Matrix 7 := Erd23Core.matrix 7 0x499b3

def tags97_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (1, [0, 6]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (1, [1, 5]), (0, [1, 6]), (1, [2, 3]), (1, [2, 4]), (1, [2, 5]), (0, [2, 6]), (0, [3, 4]), (0, [3, 5]), (1, [3, 6]), (0, [4, 5]), (0, [4, 6]), (0, [5, 6])]

def tags97_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [1, 0, 5]), (3, [0, 1, 6]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [0, 2, 6]), (0, [0, 3, 4]), (0, [0, 3, 5]), (3, [6, 0, 3]), (0, [0, 4, 5]), (1, [0, 6, 4]), (1, [0, 6, 5]), (3, [3, 1, 2]), (3, [4, 1, 2]), (3, [5, 1, 2]), (0, [1, 2, 6]), (3, [1, 3, 4]), (3, [1, 3, 5]), (3, [3, 1, 6]), (3, [1, 4, 5]), (1, [1, 4, 6]), (1, [1, 5, 6]), (3, [2, 3, 4]), (3, [2, 3, 5]), (3, [3, 2, 6]), (3, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 5, 6]), (0, [3, 4, 5]), (1, [3, 6, 4]), (1, [3, 6, 5]), (0, [4, 5, 6])]

theorem value29_97 : score29 B97 tags97_3 = (-1155966864613154663181776294400) := by
  decide +kernel

theorem value37_97 : score37 B97 tags97_3 = (-4855930598299093129406124057600) := by
  decide +kernel

theorem value48_97 : score48 B97 tags97_3 = (3408539178706926143049037929600) := by
  decide +kernel

theorem value49_97 : score49 B97 tags97_2 = (281629913126494708704364128000) := by
  decide +kernel

theorem value51_97 : score51 B97 tags97_2 = (-1170860668322862121128468806400) := by
  decide +kernel

end Erdos23Certificate89H7Small
