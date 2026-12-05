import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B79 : Matrix 7 := Erd23Core.matrix 7 0x24873

def tags79_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (1, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (1, [2, 6]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (1, [4, 5]), (0, [4, 6]), (0, [5, 6])]

def tags79_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [0, 1, 4]), (3, [1, 0, 5]), (1, [0, 1, 6]), (3, [2, 0, 3]), (3, [0, 2, 4]), (1, [0, 2, 5]), (3, [2, 0, 6]), (1, [0, 4, 3]), (0, [0, 3, 5]), (0, [0, 3, 6]), (3, [4, 0, 5]), (1, [0, 4, 6]), (0, [0, 5, 6]), (3, [3, 1, 2]), (0, [1, 2, 4]), (1, [1, 5, 2]), (1, [2, 6, 1]), (1, [1, 3, 4]), (3, [1, 3, 5]), (1, [1, 3, 6]), (3, [5, 1, 4]), (0, [1, 4, 6]), (1, [1, 5, 6]), (1, [2, 3, 4]), (1, [2, 3, 5]), (3, [2, 3, 6]), (1, [4, 5, 2]), (1, [2, 6, 4]), (1, [2, 6, 5]), (1, [4, 5, 3]), (0, [3, 4, 6]), (0, [3, 5, 6]), (1, [4, 5, 6])]

theorem value29_79 : score29 B79 tags79_3 = (1033910895007696203898375852800) := by
  decide +kernel

theorem value37_79 : score37 B79 tags79_3 = (-625702665993684145547766624000) := by
  decide +kernel

theorem value48_79 : score48 B79 tags79_3 = (-2749652604329978664685901702400) := by
  decide +kernel

theorem value49_79 : score49 B79 tags79_2 = (-803726944710589900319025168000) := by
  decide +kernel

theorem value51_79 : score51 B79 tags79_2 = (389479871070852015740256432000) := by
  decide +kernel

end Erdos23Certificate89H7Small
