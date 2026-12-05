import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked22_0 : scoreChunk 0x2084b 0 = -24155661589192648890537600 := by
  decide +kernel

theorem checked22_1 : scoreChunk 0x2084b 1 = 22095585204092898389179200 := by
  decide +kernel

theorem checked22_2 : scoreChunk 0x2084b 2 = 341964418494831034560000 := by
  decide +kernel

theorem checked22_3 : scoreChunk 0x2084b 3 = -984640176062010376987200 := by
  decide +kernel

theorem checked22_4 : scoreChunk 0x2084b 4 = 2702550527077448112384000 := by
  decide +kernel
theorem checked22 : computedScore 0x2084b < 0 := by
  rw [← sumChunks, checked22_0, checked22_1, checked22_2, checked22_3, checked22_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
