import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK38 : Erdos23Certificate85To86PaddedReplay.valid 0x6113 0xc244444486 = true := by
  decide +kernel

theorem chunkValue38_0 : scoreChunk 0x6113 0 = -101952620184175992000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x6113 0xc244444486 _ paddedOK38]
  decide +kernel

theorem chunkValue38_1 : scoreChunk 0x6113 1 = -587422628911320048000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x6113 0xc244444486 _ paddedOK38]
  decide +kernel

theorem chunkValue38_2 : scoreChunk 0x6113 2 = 390141342614863177869928320000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x6113 0xc244444486 _ paddedOK38]
  decide +kernel

theorem chunkValue38_3 : scoreChunk 0x6113 3 = -117590718563998381466836505280000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x6113 0xc244444486 _ paddedOK38]
  decide +kernel

theorem chunkValue38_4 : scoreChunk 0x6113 4 = 522579886888065556138103702880000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x6113 0xc244444486 _ paddedOK38]
  decide +kernel

theorem chunkValue38_5 : scoreChunk 0x6113 5 = -65152476733735917683066226240000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x6113 0xc244444486 _ paddedOK38]
  decide +kernel

theorem chunkValue38_6 : scoreChunk 0x6113 6 = 400661970073997858599533098400000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x6113 0xc244444486 _ paddedOK38]
  decide +kernel

theorem chunkValue38_7 : scoreChunk 0x6113 7 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x6113 0xc244444486 _ paddedOK38]
  decide +kernel

theorem chunkValue38_8 : scoreChunk 0x6113 8 = -51655647958320392411899597200000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x6113 0xc244444486 _ paddedOK38]
  decide +kernel

theorem checked38 : compactScore 0x6113 < 0 := by
  rw [← sumChunks, chunkValue38_0, chunkValue38_1, chunkValue38_2, chunkValue38_3, chunkValue38_4, chunkValue38_5, chunkValue38_6, chunkValue38_7, chunkValue38_8]
  decide +kernel

end Erdos23Certificate85To86Counted
