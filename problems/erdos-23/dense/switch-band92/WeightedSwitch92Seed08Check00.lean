import WeightedSwitch92Seed08Data

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace m92Weak9_001
theorem checked0 : entries0.all (tree.checkEntry gain 10) = true := by decide +kernel
theorem checked1 : entries1.all (tree.checkEntry gain 10) = true := by decide +kernel
theorem checked2 : entries2.all (tree.checkEntry gain 10) = true := by decide +kernel
end m92Weak9_001
end Erdos23SwitchSat
