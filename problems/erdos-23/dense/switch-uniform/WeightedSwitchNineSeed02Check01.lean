import WeightedSwitchNineSeed02Data

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace NineReducedH57Seed04
theorem checked12 : entries12.all (tree.checkEntry gain 9) = true := by decide +kernel
theorem checked13 : entries13.all (tree.checkEntry gain 9) = true := by decide +kernel
end NineReducedH57Seed04
end Erdos23SwitchSat
