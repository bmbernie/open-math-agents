import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked51_0 : scoreChunk 0x9b13 0 = -24118546001245777208114400 := by
  decide +kernel

theorem checked51_1 : scoreChunk 0x9b13 1 = 21029389119079703420812800 := by
  decide +kernel

theorem checked51_2 : scoreChunk 0x9b13 2 = 3088955213079564632558400 := by
  decide +kernel

theorem checked51_3 : scoreChunk 0x9b13 3 = 0 := by
  decide +kernel

theorem checked51_4 : scoreChunk 0x9b13 4 = 0 := by
  decide +kernel
theorem checked51 : computedScore 0x9b13 < 0 := by
  rw [← sumChunks, checked51_0, checked51_1, checked51_2, checked51_3, checked51_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
