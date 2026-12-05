import WeightedSwitchExtraSeeds07Data

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace ExtraMinH59Seed07
theorem checked0 : entries0.all (tree.checkEntry gain 7) = true := by decide +kernel
theorem checked1 : entries1.all (tree.checkEntry gain 7) = true := by decide +kernel
theorem checked2 : entries2.all (tree.checkEntry gain 7) = true := by decide +kernel
theorem checked3 : entries3.all (tree.checkEntry gain 7) = true := by decide +kernel
theorem checked4 : entries4.all (tree.checkEntry gain 7) = true := by decide +kernel
theorem checked5 : entries5.all (tree.checkEntry gain 7) = true := by decide +kernel
theorem checked6 : entries6.all (tree.checkEntry gain 7) = true := by decide +kernel
end ExtraMinH59Seed07
end Erdos23SwitchSat
