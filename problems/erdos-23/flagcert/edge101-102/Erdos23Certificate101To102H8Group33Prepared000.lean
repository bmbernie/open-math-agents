import Erdos23Certificate101To102H8Group33SplitData

namespace Erdos23Certificate101To102H8Group33
open Erdos23Enumeration Erdos23RegularEight
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem partOK0 : preparedPart0 = prepareVectors codes rowPart0 := by
  decide +kernel

theorem partCoverage0 : ∀ row ∈ rowPart0, ∀ entry ∈ row.2, entry.1 ∈ codes := by
  decide +kernel

end Erdos23Certificate101To102H8Group33
