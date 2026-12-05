import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked4_0 : scoreChunk 0xc021 0 = -163885748137708849800604800 := by
  decide +kernel

theorem checked4_1 : scoreChunk 0xc021 1 = 137710965223114755190272000 := by
  decide +kernel

theorem checked4_2 : scoreChunk 0xc021 2 = 0 := by
  decide +kernel

theorem checked4_3 : scoreChunk 0xc021 3 = 26174581153516550103513600 := by
  decide +kernel

theorem checked4_4 : scoreChunk 0xc021 4 = 0 := by
  decide +kernel
theorem checked4 : computedScore 0xc021 < 0 := by
  rw [← sumChunks, checked4_0, checked4_1, checked4_2, checked4_3, checked4_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
