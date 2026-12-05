import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK24 : Erdos23Certificate85To86PaddedReplay.valid 0x8b 0x2020488e = true := by
  decide +kernel

theorem chunkValue24_0 : scoreChunk 0x8b 0 = -42921862120423440000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x8b 0x2020488e _ paddedOK24]
  decide +kernel

theorem chunkValue24_1 : scoreChunk 0x8b 1 = -337255491509776224000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x8b 0x2020488e _ paddedOK24]
  decide +kernel

theorem chunkValue24_2 : scoreChunk 0x8b 2 = -4909930260255430254875923200000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x8b 0x2020488e _ paddedOK24]
  decide +kernel

theorem chunkValue24_3 : scoreChunk 0x8b 3 = 29319619089969551454515601120000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x8b 0x2020488e _ paddedOK24]
  decide +kernel

theorem chunkValue24_4 : scoreChunk 0x8b 4 = 196133989832647537930766503920000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x8b 0x2020488e _ paddedOK24]
  decide +kernel

theorem chunkValue24_5 : scoreChunk 0x8b 5 = 113130023255199017193908849760000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x8b 0x2020488e _ paddedOK24]
  decide +kernel

theorem chunkValue24_6 : scoreChunk 0x8b 6 = 46361195931760411331357758800000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x8b 0x2020488e _ paddedOK24]
  decide +kernel

theorem chunkValue24_7 : scoreChunk 0x8b 7 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x8b 0x2020488e _ paddedOK24]
  decide +kernel

theorem chunkValue24_8 : scoreChunk 0x8b 8 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x8b 0x2020488e _ paddedOK24]
  decide +kernel

theorem checked24 : compactScore 0x8b < 0 := by
  rw [← sumChunks, chunkValue24_0, chunkValue24_1, chunkValue24_2, chunkValue24_3, chunkValue24_4, chunkValue24_5, chunkValue24_6, chunkValue24_7, chunkValue24_8]
  decide +kernel

end Erdos23Certificate85To86Counted
