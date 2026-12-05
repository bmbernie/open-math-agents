import WeightedSwitch92Seed03Data

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace m92Weak7_007
theorem checked0 : entries0.all (tree.checkEntry gain 8) = true := by decide +kernel
end m92Weak7_007
end Erdos23SwitchSat
