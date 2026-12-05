import FlagReplayCoreTagged
import FlagReplayCoreCachedRoots
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def models2 : List Nat := [0, 1]
theorem modelSeparation2 : checkModelSeparation 2 models2 = true := by decide +kernel


def models3 : List Nat := [0, 1, 3]
theorem modelSeparation3 : checkModelSeparation 3 models3 = true := by decide +kernel

end Erdos23Certificate90H8Core
