import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked34_0 : scoreChunk 0x113 0 = -48694421325919694856338400 := by
  decide +kernel

theorem checked34_1 : scoreChunk 0x113 1 = -1732405837129309817856000 := by
  decide +kernel

theorem checked34_2 : scoreChunk 0x113 2 = 12744292506616533879360000 := by
  decide +kernel

theorem checked34_3 : scoreChunk 0x113 3 = 37682332990857889608835200 := by
  decide +kernel

theorem checked34_4 : scoreChunk 0x113 4 = 0 := by
  decide +kernel
theorem checked34 : computedScore 0x113 < 0 := by
  rw [← sumChunks, checked34_0, checked34_1, checked34_2, checked34_3, checked34_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
