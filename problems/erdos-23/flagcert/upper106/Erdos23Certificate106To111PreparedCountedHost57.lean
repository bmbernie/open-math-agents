import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked57_0 : scoreChunk 0x109b13 0 = 32842720295170114389984000 := by
  decide +kernel

theorem checked57_1 : scoreChunk 0x109b13 1 = 14555869988764242575193600 := by
  decide +kernel

theorem checked57_2 : scoreChunk 0x109b13 2 = -24306044819601103180339200 := by
  decide +kernel

theorem checked57_3 : scoreChunk 0x109b13 3 = -23092747063204832553484800 := by
  decide +kernel

theorem checked57_4 : scoreChunk 0x109b13 4 = 0 := by
  decide +kernel
theorem checked57 : computedScore 0x109b13 < 0 := by
  rw [← sumChunks, checked57_0, checked57_1, checked57_2, checked57_3, checked57_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
