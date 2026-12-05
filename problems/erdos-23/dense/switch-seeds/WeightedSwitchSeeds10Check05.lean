import WeightedSwitchSeeds10Data

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace H56Seed45
theorem checked60 : entries60.all (tree.checkEntry gain 10) = true := by decide +kernel
theorem checked61 : entries61.all (tree.checkEntry gain 10) = true := by decide +kernel
theorem checked62 : entries62.all (tree.checkEntry gain 10) = true := by decide +kernel
end H56Seed45
end Erdos23SwitchSat
