import WeightedSwitchExtraSeeds02Data

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace ExtraMinH56Seed02
theorem checked12 : entries12.all (tree.checkEntry gain 10) = true := by decide +kernel
theorem checked13 : entries13.all (tree.checkEntry gain 10) = true := by decide +kernel
theorem checked14 : entries14.all (tree.checkEntry gain 10) = true := by decide +kernel
theorem checked15 : entries15.all (tree.checkEntry gain 10) = true := by decide +kernel
theorem checked16 : entries16.all (tree.checkEntry gain 10) = true := by decide +kernel
theorem checked17 : entries17.all (tree.checkEntry gain 10) = true := by decide +kernel
end ExtraMinH56Seed02
end Erdos23SwitchSat
