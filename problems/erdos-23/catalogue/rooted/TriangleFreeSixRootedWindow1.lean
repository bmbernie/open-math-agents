import TriangleFreeSixRootedData

namespace TriangleFreeSixRooted

open Erdos23Enumeration Erdos23Catalogue.RootedEnumeration

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem checked1 :
    checkRootedWindow (by decide : 0 < 6) TriangleFreeTenCoverage.masks6.maskArray
      targets rows 12 12 = true := by
  decide +kernel

end TriangleFreeSixRooted
