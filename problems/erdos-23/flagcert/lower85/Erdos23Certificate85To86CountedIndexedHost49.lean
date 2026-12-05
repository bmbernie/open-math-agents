import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK49 : Erdos23Certificate85To86PaddedReplay.valid 0x110713 0x8a08c24464a6 = true := by
  decide +kernel

theorem chunkValue49_0 : scoreChunk 0x110713 0 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x110713 0x8a08c24464a6 _ paddedOK49]
  decide +kernel

theorem chunkValue49_1 : scoreChunk 0x110713 1 = -684322398157216896000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x110713 0x8a08c24464a6 _ paddedOK49]
  decide +kernel

theorem chunkValue49_2 : scoreChunk 0x110713 2 = -603648325197471930468851848320000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x110713 0x8a08c24464a6 _ paddedOK49]
  decide +kernel

theorem chunkValue49_3 : scoreChunk 0x110713 3 = -233228685907807173364458807360000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x110713 0x8a08c24464a6 _ paddedOK49]
  decide +kernel

theorem chunkValue49_4 : scoreChunk 0x110713 4 = 677891337609657539375550995760000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x110713 0x8a08c24464a6 _ paddedOK49]
  decide +kernel

theorem chunkValue49_5 : scoreChunk 0x110713 5 = 209010808077306553485002848320000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x110713 0x8a08c24464a6 _ paddedOK49]
  decide +kernel

theorem chunkValue49_6 : scoreChunk 0x110713 6 = 625664291732527494675833663520000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x110713 0x8a08c24464a6 _ paddedOK49]
  decide +kernel

theorem chunkValue49_7 : scoreChunk 0x110713 7 = -20761858090663402677550867512000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x110713 0x8a08c24464a6 _ paddedOK49]
  decide +kernel

theorem chunkValue49_8 : scoreChunk 0x110713 8 = 29252337767131669585381103040000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x110713 0x8a08c24464a6 _ paddedOK49]
  decide +kernel

theorem checked49 : compactScore 0x110713 < 0 := by
  rw [← sumChunks, chunkValue49_0, chunkValue49_1, chunkValue49_2, chunkValue49_3, chunkValue49_4, chunkValue49_5, chunkValue49_6, chunkValue49_7, chunkValue49_8]
  decide +kernel

end Erdos23Certificate85To86Counted
