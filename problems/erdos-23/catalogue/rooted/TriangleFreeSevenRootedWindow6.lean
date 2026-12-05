import TriangleFreeSevenRootedData

namespace TriangleFreeSevenRooted

open Erdos23Enumeration Erdos23Catalogue.RootedEnumeration

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem checked6 :
    checkRootedWindow (by decide : 0 < 7) TriangleFreeTenCoverage.masks7.maskArray
      targets rows 72 12 = true := by
  decide +kernel

end TriangleFreeSevenRooted
