import WeightedSwitchMinFiveSeed03Data

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace Min5ReducedH58Seed03
theorem checked24 : entries24.all (tree.checkEntry gain 8) = true := by decide +kernel
theorem checked25 : entries25.all (tree.checkEntry gain 8) = true := by decide +kernel
end Min5ReducedH58Seed03
end Erdos23SwitchSat
