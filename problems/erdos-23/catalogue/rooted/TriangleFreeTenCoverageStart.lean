import TriangleFreeTenCoverageData

namespace TriangleFreeTenCoverage
open Erdos23Enumeration Erdos23Catalogue.LocalReplay

theorem covered1 : Covers 1 0 masks1.maskArray.toList := covers_one

end TriangleFreeTenCoverage
