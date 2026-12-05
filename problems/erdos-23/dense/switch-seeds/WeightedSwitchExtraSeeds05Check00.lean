import WeightedSwitchExtraSeeds05Data

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace ExtraMinH57Seed05
theorem checked0 : entries0.all (tree.checkEntry gain 9) = true := by decide +kernel
theorem checked1 : entries1.all (tree.checkEntry gain 9) = true := by decide +kernel
theorem checked2 : entries2.all (tree.checkEntry gain 9) = true := by decide +kernel
theorem checked3 : entries3.all (tree.checkEntry gain 9) = true := by decide +kernel
theorem checked4 : entries4.all (tree.checkEntry gain 9) = true := by decide +kernel
end ExtraMinH57Seed05
end Erdos23SwitchSat
