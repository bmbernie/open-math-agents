import WeightedSwitch92Seed11Data

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace m92Weak9_004
theorem checked48 : entries48.all (tree.checkEntry gain 10) = true := by decide +kernel
theorem checked49 : entries49.all (tree.checkEntry gain 10) = true := by decide +kernel
theorem checked50 : entries50.all (tree.checkEntry gain 10) = true := by decide +kernel
end m92Weak9_004
end Erdos23SwitchSat
