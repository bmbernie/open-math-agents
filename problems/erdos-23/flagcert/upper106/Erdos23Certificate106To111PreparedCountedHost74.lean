import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked74_0 : scoreChunk 0x4073 0 = -2406193780592512806885600 := by
  decide +kernel

theorem checked74_1 : scoreChunk 0x4073 1 = -12400581508960026001286400 := by
  decide +kernel

theorem checked74_2 : scoreChunk 0x4073 2 = -3445891230490253589700800 := by
  decide +kernel

theorem checked74_3 : scoreChunk 0x4073 3 = 18252464823244734136008000 := by
  decide +kernel

theorem checked74_4 : scoreChunk 0x4073 4 = 0 := by
  decide +kernel
theorem checked74 : computedScore 0x4073 < 0 := by
  rw [← sumChunks, checked74_0, checked74_1, checked74_2, checked74_3, checked74_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
