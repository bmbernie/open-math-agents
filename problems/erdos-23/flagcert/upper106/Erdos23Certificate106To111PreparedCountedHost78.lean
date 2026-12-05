import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked78_0 : scoreChunk 0xc873 0 = 38258279960636231928022800 := by
  decide +kernel

theorem checked78_1 : scoreChunk 0xc873 1 = -11797119179588724082248000 := by
  decide +kernel

theorem checked78_2 : scoreChunk 0xc873 2 = -19416830204757605041027200 := by
  decide +kernel

theorem checked78_3 : scoreChunk 0xc873 3 = -7427092740997151606294400 := by
  decide +kernel

theorem checked78_4 : scoreChunk 0xc873 4 = 382560534729903558240000 := by
  decide +kernel
theorem checked78 : computedScore 0xc873 < 0 := by
  rw [← sumChunks, checked78_0, checked78_1, checked78_2, checked78_3, checked78_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
