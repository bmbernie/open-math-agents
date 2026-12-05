import Erdos23Certificate101To102H8Group33SplitData

namespace Erdos23Certificate101To102H8Group33
open Erdos23Enumeration Erdos23RegularEight
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem partOK4 : preparedPart4 = prepareVectors codes rowPart4 := by
  decide +kernel

theorem partCoverage4 : ∀ row ∈ rowPart4, ∀ entry ∈ row.2, entry.1 ∈ codes := by
  decide +kernel

end Erdos23Certificate101To102H8Group33
