import FlagReplayCoreTagged

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def models4 : List Nat := [0, 1, 3, 11, 12, 13, 30]
theorem modelSeparation4 : checkModelSeparation 4 models4 = true := by decide +kernel

def models5 : List Nat := [0, 1, 3, 11, 12, 13, 30, 75, 76, 77, 86, 94, 222, 236]
theorem modelSeparation5 : checkModelSeparation 5 models5 = true := by decide +kernel

def models6 : List Nat := [0, 1, 3, 11, 12, 13, 30, 75, 76, 77, 86, 94, 222, 236, 1099, 1100, 1101, 1108, 1109, 1110, 1118, 1182, 1184, 1185, 1187, 1196, 1197, 1246, 1260, 3294, 3296, 3298, 3302, 3308, 3440, 3448, 3576, 7672]
theorem modelSeparation6 : checkModelSeparation 6 models6 = true := by decide +kernel

end Erdos23Certificate103R1H8Core
