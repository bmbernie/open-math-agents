import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked36_0 : scoreChunk 0x82113 0 = -89948074236188538209846400 := by
  decide +kernel

theorem checked36_1 : scoreChunk 0x82113 1 = 59409652538717841402748800 := by
  decide +kernel

theorem checked36_2 : scoreChunk 0x82113 2 = 37424619274235384104833600 := by
  decide +kernel

theorem checked36_3 : scoreChunk 0x82113 3 = -33970229796328219978795200 := by
  decide +kernel

theorem checked36_4 : scoreChunk 0x82113 4 = 0 := by
  decide +kernel
theorem checked36 : computedScore 0x82113 < 0 := by
  rw [← sumChunks, checked36_0, checked36_1, checked36_2, checked36_3, checked36_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
