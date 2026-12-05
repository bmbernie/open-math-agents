import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked77_0 : scoreChunk 0x4873 0 = 73406192541858388984651200 := by
  decide +kernel

theorem checked77_1 : scoreChunk 0x4873 1 = 0 := by
  decide +kernel

theorem checked77_2 : scoreChunk 0x4873 2 = -24141759520956583828324800 := by
  decide +kernel

theorem checked77_3 : scoreChunk 0x4873 3 = -49264634970784083441696000 := by
  decide +kernel

theorem checked77_4 : scoreChunk 0x4873 4 = 0 := by
  decide +kernel
theorem checked77 : computedScore 0x4873 < 0 := by
  rw [← sumChunks, checked77_0, checked77_1, checked77_2, checked77_3, checked77_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
