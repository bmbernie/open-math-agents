import WeightedSwitchUniformSeed07Data

namespace Erdos23SwitchSat
open Packed
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace UniformD9FiveH57Seed36
theorem checked24 : entries24.all (tree.checkEntry gain 9) = true := by decide +kernel
theorem checked25 : entries25.all (tree.checkEntry gain 9) = true := by decide +kernel
theorem checked26 : entries26.all (tree.checkEntry gain 9) = true := by decide +kernel
theorem checked27 : entries27.all (tree.checkEntry gain 9) = true := by decide +kernel
end UniformD9FiveH57Seed36
end Erdos23SwitchSat
