import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked54_0 : scoreChunk 0x41b13 0 = -10575835847974906374840000 := by
  decide +kernel

theorem checked54_1 : scoreChunk 0x41b13 1 = 28200399048295914892195200 := by
  decide +kernel

theorem checked54_2 : scoreChunk 0x41b13 2 = -11082243189278796910368000 := by
  decide +kernel

theorem checked54_3 : scoreChunk 0x41b13 3 = -6542521628343645652826400 := by
  decide +kernel

theorem checked54_4 : scoreChunk 0x41b13 4 = 0 := by
  decide +kernel
theorem checked54 : computedScore 0x41b13 < 0 := by
  rw [← sumChunks, checked54_0, checked54_1, checked54_2, checked54_3, checked54_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
