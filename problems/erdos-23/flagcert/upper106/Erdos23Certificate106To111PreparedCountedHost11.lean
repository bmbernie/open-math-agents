import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked11_0 : scoreChunk 0x20861 0 = -98221816540542882546878400 := by
  decide +kernel

theorem checked11_1 : scoreChunk 0x20861 1 = 80059301474591864924625600 := by
  decide +kernel

theorem checked11_2 : scoreChunk 0x20861 2 = 0 := by
  decide +kernel

theorem checked11_3 : scoreChunk 0x20861 3 = 18162313386040593274315200 := by
  decide +kernel

theorem checked11_4 : scoreChunk 0x20861 4 = 0 := by
  decide +kernel
theorem checked11 : computedScore 0x20861 < 0 := by
  rw [← sumChunks, checked11_0, checked11_1, checked11_2, checked11_3, checked11_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
