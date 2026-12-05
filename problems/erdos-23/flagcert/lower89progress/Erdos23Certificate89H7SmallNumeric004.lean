import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B4 : Matrix 7 := Erd23Core.matrix 7 0xc021

def tags4_2 : List (RootTag 7) := [(1, [0, 1]), (0, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (1, [0, 6]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (1, [4, 5]), (0, [4, 6]), (0, [5, 6])]

def tags4_3 : List (RootTag 7) := [(1, [0, 1, 2]), (1, [0, 1, 3]), (1, [0, 1, 4]), (1, [0, 1, 5]), (3, [0, 1, 6]), (1, [2, 3, 0]), (0, [0, 2, 4]), (0, [0, 2, 5]), (1, [0, 6, 2]), (0, [0, 3, 4]), (0, [0, 3, 5]), (1, [0, 6, 3]), (1, [4, 5, 0]), (1, [0, 6, 4]), (1, [0, 6, 5]), (1, [2, 3, 1]), (0, [1, 2, 4]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 3, 4]), (0, [1, 3, 5]), (0, [1, 3, 6]), (1, [4, 5, 1]), (0, [1, 4, 6]), (0, [1, 5, 6]), (1, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (1, [4, 5, 2]), (0, [2, 4, 6]), (0, [2, 5, 6]), (1, [4, 5, 3]), (0, [3, 4, 6]), (0, [3, 5, 6]), (1, [4, 5, 6])]

theorem value29_4 : score29 B4 tags4_3 = (0) := by
  decide +kernel

theorem value37_4 : score37 B4 tags4_3 = (-1569704734393080714423161798400) := by
  decide +kernel

theorem value48_4 : score48 B4 tags4_3 = (-741595459010136116751900057600) := by
  decide +kernel

theorem value49_4 : score49 B4 tags4_2 = (-1237908422512540719703224000000) := by
  decide +kernel

theorem value51_4 : score51 B4 tags4_2 = (42217599113047761019129497600) := by
  decide +kernel

end Erdos23Certificate89H7Small
