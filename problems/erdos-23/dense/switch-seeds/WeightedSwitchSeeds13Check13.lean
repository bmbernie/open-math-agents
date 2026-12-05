import WeightedSwitchSeeds13Data

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace H56Seed39
theorem checked156 : entries156.all (tree.checkEntry gain 10) = true := by decide +kernel
theorem checked157 : entries157.all (tree.checkEntry gain 10) = true := by decide +kernel
theorem checked158 : entries158.all (tree.checkEntry gain 10) = true := by decide +kernel
theorem checked159 : entries159.all (tree.checkEntry gain 10) = true := by decide +kernel
end H56Seed39
end Erdos23SwitchSat
