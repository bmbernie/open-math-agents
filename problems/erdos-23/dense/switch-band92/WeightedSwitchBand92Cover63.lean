import WeightedSwitchBand92Numeric

namespace Erdos23SwitchSat.Band92
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem cover63 : checkBoxCover seeds63 boxes63 = true := by decide +kernel
end Erdos23SwitchSat.Band92
