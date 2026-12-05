import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked104_0 : scoreChunk 0xe5b3 0 = 0 := by
  decide +kernel

theorem checked104_1 : scoreChunk 0xe5b3 1 = 2542064548957576518816000 := by
  decide +kernel

theorem checked104_2 : scoreChunk 0xe5b3 2 = 9669513177439848016610400 := by
  decide +kernel

theorem checked104_3 : scoreChunk 0xe5b3 3 = -16635378196400110391246400 := by
  decide +kernel

theorem checked104_4 : scoreChunk 0xe5b3 4 = 4423598850514079328768000 := by
  decide +kernel
theorem checked104 : computedScore 0xe5b3 < 0 := by
  rw [← sumChunks, checked104_0, checked104_1, checked104_2, checked104_3, checked104_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
