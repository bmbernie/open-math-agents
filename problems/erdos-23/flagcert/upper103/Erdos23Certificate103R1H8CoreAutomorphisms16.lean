import Erdos23Certificate103R1H8CoreTaggedData

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem autosOK16 : taggedAutos16 = prunedRoots (matrix 6 0x56) (matrix 6 0x56) := by
  decide +kernel

theorem autosOK17 : taggedAutos17 = prunedRoots (matrix 6 0x5e) (matrix 6 0x5e) := by
  decide +kernel

theorem autosOK18 : taggedAutos18 = prunedRoots (matrix 6 0x454) (matrix 6 0x454) := by
  decide +kernel

theorem autosOK19 : taggedAutos19 = prunedRoots (matrix 6 0x455) (matrix 6 0x455) := by
  decide +kernel

theorem autosOK20 : taggedAutos20 = prunedRoots (matrix 6 0x45e) (matrix 6 0x45e) := by
  decide +kernel

theorem autosOK21 : taggedAutos21 = prunedRoots (matrix 6 0x4a1) (matrix 6 0x4a1) := by
  decide +kernel

theorem autosOK22 : taggedAutos22 = prunedRoots (matrix 6 0x4a3) (matrix 6 0x4a3) := by
  decide +kernel

theorem autosOK23 : taggedAutos23 = prunedRoots (matrix 6 0x49e) (matrix 6 0x49e) := by
  decide +kernel

end Erdos23Certificate103R1H8Core
