import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked66_0 : scoreChunk 0x40473 0 = 0 := by
  decide +kernel

theorem checked66_1 : scoreChunk 0x40473 1 = 6303234447995955966192000 := by
  decide +kernel

theorem checked66_2 : scoreChunk 0x40473 2 = -4537270555453570093219200 := by
  decide +kernel

theorem checked66_3 : scoreChunk 0x40473 3 = -1369139649656013736348800 := by
  decide +kernel

theorem checked66_4 : scoreChunk 0x40473 4 = -397025812887739628916000 := by
  decide +kernel
theorem checked66 : computedScore 0x40473 < 0 := by
  rw [← sumChunks, checked66_0, checked66_1, checked66_2, checked66_3, checked66_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
