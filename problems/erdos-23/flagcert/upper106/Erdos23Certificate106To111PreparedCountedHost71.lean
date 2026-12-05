import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked71_0 : scoreChunk 0x80873 0 = 26250472981393953595845600 := by
  decide +kernel

theorem checked71_1 : scoreChunk 0x80873 1 = -41197705491901595797920000 := by
  decide +kernel

theorem checked71_2 : scoreChunk 0x80873 2 = 12689034932726708313331200 := by
  decide +kernel

theorem checked71_3 : scoreChunk 0x80873 3 = 2257996076901957087415200 := by
  decide +kernel

theorem checked71_4 : scoreChunk 0x80873 4 = 0 := by
  decide +kernel
theorem checked71 : computedScore 0x80873 < 0 := by
  rw [← sumChunks, checked71_0, checked71_1, checked71_2, checked71_3, checked71_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
