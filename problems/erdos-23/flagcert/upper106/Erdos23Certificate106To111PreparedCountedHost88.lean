import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked88_0 : scoreChunk 0x1005b3 0 = 0 := by
  decide +kernel

theorem checked88_1 : scoreChunk 0x1005b3 1 = -25559459447628007560758400 := by
  decide +kernel

theorem checked88_2 : scoreChunk 0x1005b3 2 = 10651842319255901558959200 := by
  decide +kernel

theorem checked88_3 : scoreChunk 0x1005b3 3 = 14907415817688176272248000 := by
  decide +kernel

theorem checked88_4 : scoreChunk 0x1005b3 4 = 0 := by
  decide +kernel
theorem checked88 : computedScore 0x1005b3 < 0 := by
  rw [← sumChunks, checked88_0, checked88_1, checked88_2, checked88_3, checked88_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
