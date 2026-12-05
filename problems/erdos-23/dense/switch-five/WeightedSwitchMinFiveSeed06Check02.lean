import WeightedSwitchMinFiveSeed06Data

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace Min5ReducedH59Seed06
theorem checked24 : entries24.all (tree.checkEntry gain 7) = true := by decide +kernel
theorem checked25 : entries25.all (tree.checkEntry gain 7) = true := by decide +kernel
theorem checked26 : entries26.all (tree.checkEntry gain 7) = true := by decide +kernel
theorem checked27 : entries27.all (tree.checkEntry gain 7) = true := by decide +kernel
end Min5ReducedH59Seed06
end Erdos23SwitchSat
