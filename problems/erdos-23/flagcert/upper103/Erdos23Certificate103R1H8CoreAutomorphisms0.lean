import Erdos23Certificate103R1H8CoreTaggedData

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem autosOK0 : taggedAutos0 = prunedRoots (matrix 4 0x1) (matrix 4 0x1) := by
  decide +kernel

theorem autosOK1 : taggedAutos1 = prunedRoots (matrix 4 0x3) (matrix 4 0x3) := by
  decide +kernel

theorem autosOK2 : taggedAutos2 = prunedRoots (matrix 4 0xb) (matrix 4 0xb) := by
  decide +kernel

theorem autosOK3 : taggedAutos3 = prunedRoots (matrix 5 0x0) (matrix 5 0x0) := by
  decide +kernel

theorem autosOK4 : taggedAutos4 = prunedRoots (matrix 5 0x4b) (matrix 5 0x4b) := by
  decide +kernel

theorem autosOK5 : taggedAutos5 = prunedRoots (matrix 5 0xc) (matrix 5 0xc) := by
  decide +kernel

theorem autosOK6 : taggedAutos6 = prunedRoots (matrix 5 0x4c) (matrix 5 0x4c) := by
  decide +kernel

theorem autosOK7 : taggedAutos7 = prunedRoots (matrix 5 0xde) (matrix 5 0xde) := by
  decide +kernel

end Erdos23Certificate103R1H8Core
