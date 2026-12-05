import WeightedSwitchUniformSeed17Data

namespace Erdos23SwitchSat
open Packed
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace UniformD91AllH57Seed06
theorem checked24 : entries24.all (tree.checkEntry gain 9) = true := by decide +kernel
theorem checked25 : entries25.all (tree.checkEntry gain 9) = true := by decide +kernel
end UniformD91AllH57Seed06
end Erdos23SwitchSat
