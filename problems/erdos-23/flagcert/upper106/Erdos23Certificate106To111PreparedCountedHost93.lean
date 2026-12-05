import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked93_0 : scoreChunk 0x19b3 0 = 0 := by
  decide +kernel

theorem checked93_1 : scoreChunk 0x19b3 1 = -1449759001171964485824000 := by
  decide +kernel

theorem checked93_2 : scoreChunk 0x19b3 2 = -2590233247930527120883200 := by
  decide +kernel

theorem checked93_3 : scoreChunk 0x19b3 3 = 132114744912433104499200 := by
  decide +kernel

theorem checked93_4 : scoreChunk 0x19b3 4 = 3907675876269839686291200 := by
  decide +kernel
theorem checked93 : computedScore 0x19b3 < 0 := by
  rw [← sumChunks, checked93_0, checked93_1, checked93_2, checked93_3, checked93_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
