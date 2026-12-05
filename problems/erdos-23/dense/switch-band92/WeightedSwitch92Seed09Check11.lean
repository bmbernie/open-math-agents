import WeightedSwitch92Seed09Data

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace m92Weak9_002
theorem checked132 : entries132.all (tree.checkEntry gain 10) = true := by decide +kernel
theorem checked133 : entries133.all (tree.checkEntry gain 10) = true := by decide +kernel
theorem checked134 : entries134.all (tree.checkEntry gain 10) = true := by decide +kernel
theorem checked135 : entries135.all (tree.checkEntry gain 10) = true := by decide +kernel
end m92Weak9_002
end Erdos23SwitchSat
