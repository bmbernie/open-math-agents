import Erdos23Certificate103R1H8CoreTaggedData

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem autosOK8 : taggedAutos8 = prunedRoots (matrix 6 0x0) (matrix 6 0x0) := by
  decide +kernel

theorem autosOK9 : taggedAutos9 = prunedRoots (matrix 6 0x3) (matrix 6 0x3) := by
  decide +kernel

theorem autosOK10 : taggedAutos10 = prunedRoots (matrix 6 0xb) (matrix 6 0xb) := by
  decide +kernel

theorem autosOK11 : taggedAutos11 = prunedRoots (matrix 6 0x4b) (matrix 6 0x4b) := by
  decide +kernel

theorem autosOK12 : taggedAutos12 = prunedRoots (matrix 6 0x4c) (matrix 6 0x4c) := by
  decide +kernel

theorem autosOK13 : taggedAutos13 = prunedRoots (matrix 6 0xd) (matrix 6 0xd) := by
  decide +kernel

theorem autosOK14 : taggedAutos14 = prunedRoots (matrix 6 0x4d) (matrix 6 0x4d) := by
  decide +kernel

theorem autosOK15 : taggedAutos15 = prunedRoots (matrix 6 0x44d) (matrix 6 0x44d) := by
  decide +kernel

end Erdos23Certificate103R1H8Core
