import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked86_0 : scoreChunk 0x105b3 0 = 20550846242118141075820800 := by
  decide +kernel

theorem checked86_1 : scoreChunk 0x105b3 1 = -4529370530124731971250400 := by
  decide +kernel

theorem checked86_2 : scoreChunk 0x105b3 2 = -8067650046187938206016000 := by
  decide +kernel

theorem checked86_3 : scoreChunk 0x105b3 3 = -5063440499201536180082400 := by
  decide +kernel

theorem checked86_4 : scoreChunk 0x105b3 4 = -2890586842417992582902400 := by
  decide +kernel
theorem checked86 : computedScore 0x105b3 < 0 := by
  rw [← sumChunks, checked86_0, checked86_1, checked86_2, checked86_3, checked86_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
