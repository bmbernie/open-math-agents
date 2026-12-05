import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked29_0 : scoreChunk 0x8108b 0 = -26669329688686793909020800 := by
  decide +kernel

theorem checked29_1 : scoreChunk 0x8108b 1 = 62690168449712135793600 := by
  decide +kernel

theorem checked29_2 : scoreChunk 0x8108b 2 = 8240284335555270123710400 := by
  decide +kernel

theorem checked29_3 : scoreChunk 0x8108b 3 = 18366153578191095381693600 := by
  decide +kernel

theorem checked29_4 : scoreChunk 0x8108b 4 = 0 := by
  decide +kernel
theorem checked29 : computedScore 0x8108b < 0 := by
  rw [← sumChunks, checked29_0, checked29_1, checked29_2, checked29_3, checked29_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
