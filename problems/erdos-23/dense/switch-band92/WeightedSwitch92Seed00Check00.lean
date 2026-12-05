import WeightedSwitch92Seed00Data

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace m92Weak6_008
theorem checked0 : entries0.all (tree.checkEntry gain 7) = true := by decide +kernel
end m92Weak6_008
end Erdos23SwitchSat
