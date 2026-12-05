import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK82 : Erdos23Certificate85To86PaddedReplay.valid 0x1b3 0x60c64c86 = true := by
  decide +kernel

theorem chunkValue82_0 : scoreChunk 0x1b3 0 = -233765437703900256000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x1b3 0x60c64c86 _ paddedOK82]
  decide +kernel

theorem chunkValue82_1 : scoreChunk 0x1b3 1 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x1b3 0x60c64c86 _ paddedOK82]
  decide +kernel

theorem chunkValue82_2 : scoreChunk 0x1b3 2 = 231775889556150494186436161280000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x1b3 0x60c64c86 _ paddedOK82]
  decide +kernel

theorem chunkValue82_3 : scoreChunk 0x1b3 3 = -106886837771297175635062588800000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x1b3 0x60c64c86 _ paddedOK82]
  decide +kernel

theorem chunkValue82_4 : scoreChunk 0x1b3 4 = 457417775559037701852532519200000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x1b3 0x60c64c86 _ paddedOK82]
  decide +kernel

theorem chunkValue82_5 : scoreChunk 0x1b3 5 = -388157323730498822425748407200000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x1b3 0x60c64c86 _ paddedOK82]
  decide +kernel

theorem chunkValue82_6 : scoreChunk 0x1b3 6 = 17498069545310157837867427440000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x1b3 0x60c64c86 _ paddedOK82]
  decide +kernel

theorem chunkValue82_7 : scoreChunk 0x1b3 7 = 21975629014076794785748958400000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x1b3 0x60c64c86 _ paddedOK82]
  decide +kernel

theorem chunkValue82_8 : scoreChunk 0x1b3 8 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x1b3 0x60c64c86 _ paddedOK82]
  decide +kernel

theorem checked82 : compactScore 0x1b3 < 0 := by
  rw [← sumChunks, chunkValue82_0, chunkValue82_1, chunkValue82_2, chunkValue82_3, chunkValue82_4, chunkValue82_5, chunkValue82_6, chunkValue82_7, chunkValue82_8]
  decide +kernel

end Erdos23Certificate85To86Counted
