import Erdos23Certificate103R1H8CoreTaggedData

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem autosOK40 : taggedAutos40 = prunedRoots (matrix 6 0x44c) (matrix 6 0x44c) := by
  decide +kernel

theorem autosOK41 : taggedAutos41 = prunedRoots (matrix 6 0x1e) (matrix 6 0x1e) := by
  decide +kernel

theorem autosOK42 : taggedAutos42 = prunedRoots (matrix 6 0x456) (matrix 6 0x456) := by
  decide +kernel

theorem autosOK43 : taggedAutos43 = prunedRoots (matrix 6 0x4a0) (matrix 6 0x4a0) := by
  decide +kernel

theorem autosOK44 : taggedAutos44 = prunedRoots (matrix 6 0x44b) (matrix 6 0x44b) := by
  decide +kernel

theorem autosOK45 : taggedAutos45 = prunedRoots (matrix 6 0x1df8) (matrix 6 0x1df8) := by
  decide +kernel

theorem autosOK46 : taggedAutos46 = prunedRoots (matrix 5 0x1) (matrix 5 0x1) := by
  decide +kernel

theorem autosOK47 : taggedAutos47 = prunedRoots (matrix 5 0x4d) (matrix 5 0x4d) := by
  decide +kernel

end Erdos23Certificate103R1H8Core
