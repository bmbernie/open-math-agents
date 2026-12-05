import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked63_0 : scoreChunk 0x473 0 = -8721599589060321993676800 := by
  decide +kernel

theorem checked63_1 : scoreChunk 0x473 1 = -16319290434990215348217600 := by
  decide +kernel

theorem checked63_2 : scoreChunk 0x473 2 = 4309309158681953295076800 := by
  decide +kernel

theorem checked63_3 : scoreChunk 0x473 3 = 21128405192269583558980800 := by
  decide +kernel

theorem checked63_4 : scoreChunk 0x473 4 = -397025812887739628916000 := by
  decide +kernel
theorem checked63 : computedScore 0x473 < 0 := by
  rw [← sumChunks, checked63_0, checked63_1, checked63_2, checked63_3, checked63_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
