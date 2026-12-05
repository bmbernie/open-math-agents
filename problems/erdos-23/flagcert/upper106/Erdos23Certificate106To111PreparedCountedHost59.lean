import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked59_0 : scoreChunk 0x4033 0 = 109660825273112237204064000 := by
  decide +kernel

theorem checked59_1 : scoreChunk 0x4033 1 = 8845230230597605820006400 := by
  decide +kernel

theorem checked59_2 : scoreChunk 0x4033 2 = 0 := by
  decide +kernel

theorem checked59_3 : scoreChunk 0x4033 3 = -118506257628671219452593600 := by
  decide +kernel

theorem checked59_4 : scoreChunk 0x4033 4 = 0 := by
  decide +kernel
theorem checked59 : computedScore 0x4033 < 0 := by
  rw [← sumChunks, checked59_0, checked59_1, checked59_2, checked59_3, checked59_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
