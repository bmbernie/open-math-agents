import WeightedSwitchNineSeed05Data

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace D9ClippedH57Seed00
theorem checked108 : entries108.all (tree.checkEntry gain 9) = true := by decide +kernel
theorem checked109 : entries109.all (tree.checkEntry gain 9) = true := by decide +kernel
theorem checked110 : entries110.all (tree.checkEntry gain 9) = true := by decide +kernel
end D9ClippedH57Seed00
end Erdos23SwitchSat
