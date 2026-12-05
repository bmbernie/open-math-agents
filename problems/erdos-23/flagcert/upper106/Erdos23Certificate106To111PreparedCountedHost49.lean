import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked49_0 : scoreChunk 0x110713 0 = 21460570106530233311006400 := by
  decide +kernel

theorem checked49_1 : scoreChunk 0x110713 1 = -5840853447515006421691200 := by
  decide +kernel

theorem checked49_2 : scoreChunk 0x110713 2 = -7325400232710736026470400 := by
  decide +kernel

theorem checked49_3 : scoreChunk 0x110713 3 = -8294518097356903869772800 := by
  decide +kernel

theorem checked49_4 : scoreChunk 0x110713 4 = 0 := by
  decide +kernel
theorem checked49 : computedScore 0x110713 < 0 := by
  rw [← sumChunks, checked49_0, checked49_1, checked49_2, checked49_3, checked49_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
