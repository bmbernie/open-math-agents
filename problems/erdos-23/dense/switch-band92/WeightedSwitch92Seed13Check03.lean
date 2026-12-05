import WeightedSwitch92Seed13Data

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace m92Weak9_009
theorem checked36 : entries36.all (tree.checkEntry gain 10) = true := by decide +kernel
theorem checked37 : entries37.all (tree.checkEntry gain 10) = true := by decide +kernel
theorem checked38 : entries38.all (tree.checkEntry gain 10) = true := by decide +kernel
theorem checked39 : entries39.all (tree.checkEntry gain 10) = true := by decide +kernel
theorem checked40 : entries40.all (tree.checkEntry gain 10) = true := by decide +kernel
end m92Weak9_009
end Erdos23SwitchSat
