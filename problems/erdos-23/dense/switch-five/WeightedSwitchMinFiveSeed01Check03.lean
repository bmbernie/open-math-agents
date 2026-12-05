import WeightedSwitchMinFiveSeed01Data

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace Min5ReducedH57Seed01
theorem checked36 : entries36.all (tree.checkEntry gain 9) = true := by decide +kernel
end Min5ReducedH57Seed01
end Erdos23SwitchSat
