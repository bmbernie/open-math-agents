import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK78 : Erdos23Certificate85To86PaddedReplay.valid 0xc873 0x49210c254d6 = true := by
  decide +kernel

theorem chunkValue78_0 : scoreChunk 0xc873 0 = 228860362893221136000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0xc873 0x49210c254d6 _ paddedOK78]
  decide +kernel

theorem chunkValue78_1 : scoreChunk 0xc873 1 = -82869991938956376000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0xc873 0x49210c254d6 _ paddedOK78]
  decide +kernel

theorem chunkValue78_2 : scoreChunk 0xc873 2 = 229072529792550442203525640320000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0xc873 0x49210c254d6 _ paddedOK78]
  decide +kernel

theorem chunkValue78_3 : scoreChunk 0xc873 3 = -39517593768090964268632501920000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0xc873 0x49210c254d6 _ paddedOK78]
  decide +kernel

theorem chunkValue78_4 : scoreChunk 0xc873 4 = -98712165960876187485796892400000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0xc873 0x49210c254d6 _ paddedOK78]
  decide +kernel

theorem chunkValue78_5 : scoreChunk 0xc873 5 = 33047180288176898028266484480000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0xc873 0x49210c254d6 _ paddedOK78]
  decide +kernel

theorem chunkValue78_6 : scoreChunk 0xc873 6 = -179873247019440150123093521760000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0xc873 0x49210c254d6 _ paddedOK78]
  decide +kernel

theorem chunkValue78_7 : scoreChunk 0xc873 7 = -62528860381087964955531187440000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0xc873 0x49210c254d6 _ paddedOK78]
  decide +kernel

theorem chunkValue78_8 : scoreChunk 0xc873 8 = -27620411975633711613738051000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0xc873 0x49210c254d6 _ paddedOK78]
  decide +kernel

theorem checked78 : compactScore 0xc873 < 0 := by
  rw [← sumChunks, chunkValue78_0, chunkValue78_1, chunkValue78_2, chunkValue78_3, chunkValue78_4, chunkValue78_5, chunkValue78_6, chunkValue78_7, chunkValue78_8]
  decide +kernel

end Erdos23Certificate85To86Counted
