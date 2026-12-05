import WeightedSwitchExtraSeeds00Data

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace ExtraMinH56Seed00
theorem checked36 : entries36.all (tree.checkEntry gain 10) = true := by decide +kernel
end ExtraMinH56Seed00
end Erdos23SwitchSat
