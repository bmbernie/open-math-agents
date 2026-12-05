import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked60_0 : scoreChunk 0xc033 0 = -10749498725308468552946400 := by
  decide +kernel

theorem checked60_1 : scoreChunk 0xc033 1 = 29069076989121001950052800 := by
  decide +kernel

theorem checked60_2 : scoreChunk 0xc033 2 = 659630148419502662784000 := by
  decide +kernel

theorem checked60_3 : scoreChunk 0xc033 3 = -18979410034550325752630400 := by
  decide +kernel

theorem checked60_4 : scoreChunk 0xc033 4 = 0 := by
  decide +kernel
theorem checked60 : computedScore 0xc033 < 0 := by
  rw [← sumChunks, checked60_0, checked60_1, checked60_2, checked60_3, checked60_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
