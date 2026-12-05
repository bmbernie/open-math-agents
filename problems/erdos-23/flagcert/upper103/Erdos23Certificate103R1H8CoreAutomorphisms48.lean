import Erdos23Certificate103R1H8CoreTaggedData

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem autosOK48 : taggedAutos48 = prunedRoots (matrix 5 0x56) (matrix 5 0x56) := by
  decide +kernel

theorem autosOK49 : taggedAutos49 = prunedRoots (matrix 5 0x1e) (matrix 5 0x1e) := by
  decide +kernel

theorem autosOK50 : taggedAutos50 = prunedRoots (matrix 5 0x3) (matrix 5 0x3) := by
  decide +kernel

theorem autosOK51 : taggedAutos51 = prunedRoots (matrix 5 0xb) (matrix 5 0xb) := by
  decide +kernel

theorem autosOK52 : taggedAutos52 = prunedRoots (matrix 5 0xd) (matrix 5 0xd) := by
  decide +kernel

end Erdos23Certificate103R1H8Core
