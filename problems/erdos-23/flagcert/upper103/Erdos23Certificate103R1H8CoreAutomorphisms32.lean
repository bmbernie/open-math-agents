import Erdos23Certificate103R1H8CoreTaggedData

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem autosOK32 : taggedAutos32 = prunedRoots (matrix 6 0xce6) (matrix 6 0xce6) := by
  decide +kernel

theorem autosOK33 : taggedAutos33 = prunedRoots (matrix 6 0xcde) (matrix 6 0xcde) := by
  decide +kernel

theorem autosOK34 : taggedAutos34 = prunedRoots (matrix 6 0xcec) (matrix 6 0xcec) := by
  decide +kernel

theorem autosOK35 : taggedAutos35 = prunedRoots (matrix 6 0xd70) (matrix 6 0xd70) := by
  decide +kernel

theorem autosOK36 : taggedAutos36 = prunedRoots (matrix 6 0xd78) (matrix 6 0xd78) := by
  decide +kernel

theorem autosOK37 : taggedAutos37 = prunedRoots (matrix 6 0xdf8) (matrix 6 0xdf8) := by
  decide +kernel

theorem autosOK38 : taggedAutos38 = prunedRoots (matrix 6 0x1) (matrix 6 0x1) := by
  decide +kernel

theorem autosOK39 : taggedAutos39 = prunedRoots (matrix 6 0xc) (matrix 6 0xc) := by
  decide +kernel

end Erdos23Certificate103R1H8Core
