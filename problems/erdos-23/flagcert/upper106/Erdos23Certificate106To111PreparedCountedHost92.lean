import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked92_0 : scoreChunk 0x1009b3 0 = 463514384812375099125600 := by
  decide +kernel

theorem checked92_1 : scoreChunk 0x1009b3 1 = -17592004822955270426071200 := by
  decide +kernel

theorem checked92_2 : scoreChunk 0x1009b3 2 = 17278814539391886031255200 := by
  decide +kernel

theorem checked92_3 : scoreChunk 0x1009b3 3 = 2740061358456598214772000 := by
  decide +kernel

theorem checked92_4 : scoreChunk 0x1009b3 4 = -2890586842417992582902400 := by
  decide +kernel
theorem checked92 : computedScore 0x1009b3 < 0 := by
  rw [← sumChunks, checked92_0, checked92_1, checked92_2, checked92_3, checked92_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
