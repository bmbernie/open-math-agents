import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked96_0 : scoreChunk 0x319b3 0 = 0 := by
  decide +kernel

theorem checked96_1 : scoreChunk 0x319b3 1 = 2642192305228419093504000 := by
  decide +kernel

theorem checked96_2 : scoreChunk 0x319b3 2 = 17012630678285469708480000 := by
  decide +kernel

theorem checked96_3 : scoreChunk 0x319b3 3 = 0 := by
  decide +kernel

theorem checked96_4 : scoreChunk 0x319b3 4 = -19655024601470541472104000 := by
  decide +kernel
theorem checked96 : computedScore 0x319b3 < 0 := by
  rw [← sumChunks, checked96_0, checked96_1, checked96_2, checked96_3, checked96_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
