import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked30_0 : scoreChunk 0x408b 0 = -15714407086308751217460000 := by
  decide +kernel

theorem checked30_1 : scoreChunk 0x408b 1 = -32389007258141416568928000 := by
  decide +kernel

theorem checked30_2 : scoreChunk 0x408b 2 = 8538592756256893979030400 := by
  decide +kernel

theorem checked30_3 : scoreChunk 0x408b 3 = 39564620087630527117164000 := by
  decide +kernel

theorem checked30_4 : scoreChunk 0x408b 4 = 0 := by
  decide +kernel
theorem checked30 : computedScore 0x408b < 0 := by
  rw [← sumChunks, checked30_0, checked30_1, checked30_2, checked30_3, checked30_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
