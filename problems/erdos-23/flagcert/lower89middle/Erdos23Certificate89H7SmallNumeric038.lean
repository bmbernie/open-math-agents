import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B38 : Matrix 7 := Erd23Core.matrix 7 0x6113

def tags38_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (1, [4, 5]), (0, [4, 6]), (0, [5, 6])]

def tags38_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (1, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 2, 3]), (3, [2, 0, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (0, [0, 3, 4]), (1, [3, 5, 0]), (0, [0, 3, 6]), (1, [4, 5, 0]), (0, [0, 4, 6]), (0, [0, 5, 6]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (0, [1, 2, 6]), (1, [1, 3, 4]), (3, [3, 1, 5]), (1, [1, 3, 6]), (1, [4, 5, 1]), (0, [1, 4, 6]), (0, [1, 5, 6]), (1, [2, 4, 3]), (1, [3, 5, 2]), (0, [2, 3, 6]), (3, [4, 2, 5]), (1, [2, 4, 6]), (0, [2, 5, 6]), (3, [5, 3, 4]), (0, [3, 4, 6]), (1, [3, 5, 6]), (1, [4, 5, 6])]

theorem value29_38 : score29 B38 tags38_3 = (3604358412089000213862969216000) := by
  decide +kernel

theorem value37_38 : score37 B38 tags38_3 = (-2636220231730860935589989683200) := by
  decide +kernel

theorem value48_38 : score48 B38 tags38_3 = (-3062533930435964873374711948800) := by
  decide +kernel

theorem value49_38 : score49 B38 tags38_2 = (166266040324896113860754496000) := by
  decide +kernel

theorem value51_38 : score51 B38 tags38_2 = (-1282858278438472668349374988800) := by
  decide +kernel

end Erdos23Certificate89H7Small
