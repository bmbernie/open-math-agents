import Erdos23Certificate101To102H8Group40SplitData

namespace Erdos23Certificate101To102H8Group40
open Erdos23Enumeration Erdos23RegularEight
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem partOK6 : preparedPart6 = prepareVectors codes rowPart6 := by
  decide +kernel

theorem partCoverage6 : ∀ row ∈ rowPart6, ∀ entry ∈ row.2, entry.1 ∈ codes := by
  decide +kernel

end Erdos23Certificate101To102H8Group40
