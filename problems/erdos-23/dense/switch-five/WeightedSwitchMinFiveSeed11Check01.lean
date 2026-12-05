import WeightedSwitchMinFiveSeed11Data

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace Min5ReducedH61Seed11
theorem checked12 : entries12.all (tree.checkEntry gain 5) = true := by decide +kernel
end Min5ReducedH61Seed11
end Erdos23SwitchSat
