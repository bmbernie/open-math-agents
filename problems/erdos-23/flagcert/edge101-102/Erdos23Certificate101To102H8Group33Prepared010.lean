import Erdos23Certificate101To102H8Group33SplitData

namespace Erdos23Certificate101To102H8Group33
open Erdos23Enumeration Erdos23RegularEight
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem partOK10 : preparedPart10 = prepareVectors codes rowPart10 := by
  decide +kernel

theorem partCoverage10 : ∀ row ∈ rowPart10, ∀ entry ∈ row.2, entry.1 ∈ codes := by
  decide +kernel

end Erdos23Certificate101To102H8Group33
