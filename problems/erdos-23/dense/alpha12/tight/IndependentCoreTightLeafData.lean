import IndependentCoreTightChecks
import IndependentCoreTightLeafTable

namespace IndependentCoreTightLeafData

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem targets_eq : table.maskArray.toList = IndependentCoreTight.words := by decide +kernel

end IndependentCoreTightLeafData
