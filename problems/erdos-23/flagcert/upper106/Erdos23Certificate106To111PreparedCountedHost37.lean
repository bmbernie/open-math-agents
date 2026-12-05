import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked37_0 : scoreChunk 0x182113 0 = -91469040340692620424000000 := by
  decide +kernel

theorem checked37_1 : scoreChunk 0x182113 1 = -69868687620625264280112000 := by
  decide +kernel

theorem checked37_2 : scoreChunk 0x182113 2 = 161337526415553505866912000 := by
  decide +kernel

theorem checked37_3 : scoreChunk 0x182113 3 = 0 := by
  decide +kernel

theorem checked37_4 : scoreChunk 0x182113 4 = 0 := by
  decide +kernel
theorem checked37 : computedScore 0x182113 < 0 := by
  rw [← sumChunks, checked37_0, checked37_1, checked37_2, checked37_3, checked37_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
