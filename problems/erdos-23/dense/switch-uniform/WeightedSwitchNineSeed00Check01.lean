import WeightedSwitchNineSeed00Data

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace NineReducedH57Seed02
theorem checked12 : entries12.all (tree.checkEntry gain 9) = true := by decide +kernel
end NineReducedH57Seed02
end Erdos23SwitchSat
