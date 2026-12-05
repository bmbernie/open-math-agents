import WeightedSwitchExtraSeeds06Data

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace ExtraMinH58Seed06
theorem checked12 : entries12.all (tree.checkEntry gain 8) = true := by decide +kernel
theorem checked13 : entries13.all (tree.checkEntry gain 8) = true := by decide +kernel
theorem checked14 : entries14.all (tree.checkEntry gain 8) = true := by decide +kernel
theorem checked15 : entries15.all (tree.checkEntry gain 8) = true := by decide +kernel
theorem checked16 : entries16.all (tree.checkEntry gain 8) = true := by decide +kernel
end ExtraMinH58Seed06
end Erdos23SwitchSat
