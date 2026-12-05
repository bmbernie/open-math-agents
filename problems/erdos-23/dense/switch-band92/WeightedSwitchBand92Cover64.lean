import WeightedSwitchBand92Numeric

namespace Erdos23SwitchSat.Band92
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem cover64 : checkBoxCover seeds64 boxes64 = true := by decide +kernel
end Erdos23SwitchSat.Band92
