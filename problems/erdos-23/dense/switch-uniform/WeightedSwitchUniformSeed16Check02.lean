import WeightedSwitchUniformSeed16Data

namespace Erdos23SwitchSat
open Packed
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace UniformD91AllH57Seed04
theorem checked48 : entries48.all (tree.checkEntry gain 9) = true := by decide +kernel
end UniformD91AllH57Seed04
end Erdos23SwitchSat
