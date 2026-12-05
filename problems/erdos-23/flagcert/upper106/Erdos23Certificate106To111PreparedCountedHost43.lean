import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked43_0 : scoreChunk 0x100313 0 = -218137220401183928757096000 := by
  decide +kernel

theorem checked43_1 : scoreChunk 0x100313 1 = 218137018854691040142096000 := by
  decide +kernel

theorem checked43_2 : scoreChunk 0x100313 2 = 0 := by
  decide +kernel

theorem checked43_3 : scoreChunk 0x100313 3 = 0 := by
  decide +kernel

theorem checked43_4 : scoreChunk 0x100313 4 = 0 := by
  decide +kernel
theorem checked43 : computedScore 0x100313 < 0 := by
  rw [← sumChunks, checked43_0, checked43_1, checked43_2, checked43_3, checked43_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
