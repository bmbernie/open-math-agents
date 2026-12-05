import Erdos23Certificate103R1H8CoreTaggedData

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem autosOK24 : taggedAutos24 = prunedRoots (matrix 6 0xde) (matrix 6 0xde) := by
  decide +kernel

theorem autosOK25 : taggedAutos25 = prunedRoots (matrix 6 0x4de) (matrix 6 0x4de) := by
  decide +kernel

theorem autosOK26 : taggedAutos26 = prunedRoots (matrix 6 0x4ac) (matrix 6 0x4ac) := by
  decide +kernel

theorem autosOK27 : taggedAutos27 = prunedRoots (matrix 6 0xec) (matrix 6 0xec) := by
  decide +kernel

theorem autosOK28 : taggedAutos28 = prunedRoots (matrix 6 0x4ec) (matrix 6 0x4ec) := by
  decide +kernel

theorem autosOK29 : taggedAutos29 = prunedRoots (matrix 6 0x4ad) (matrix 6 0x4ad) := by
  decide +kernel

theorem autosOK30 : taggedAutos30 = prunedRoots (matrix 6 0xce0) (matrix 6 0xce0) := by
  decide +kernel

theorem autosOK31 : taggedAutos31 = prunedRoots (matrix 6 0xce2) (matrix 6 0xce2) := by
  decide +kernel

end Erdos23Certificate103R1H8Core
