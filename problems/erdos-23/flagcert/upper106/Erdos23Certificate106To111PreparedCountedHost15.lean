import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked15_0 : scoreChunk 0xb 0 = -1715493940960767381504000 := by
  decide +kernel

theorem checked15_1 : scoreChunk 0xb 1 = -9279502199522947651579200 := by
  decide +kernel

theorem checked15_2 : scoreChunk 0xb 2 = 0 := by
  decide +kernel

theorem checked15_3 : scoreChunk 0xb 3 = 10994794550217056327313600 := by
  decide +kernel

theorem checked15_4 : scoreChunk 0xb 4 = 0 := by
  decide +kernel
theorem checked15 : computedScore 0xb < 0 := by
  rw [← sumChunks, checked15_0, checked15_1, checked15_2, checked15_3, checked15_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
