import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK18 : Erdos23Certificate85To86PaddedReplay.valid 0x844b 0x408102040fe = true := by
  decide +kernel

theorem chunkValue18_0 : scoreChunk 0x844b 0 = -1109622929389615872000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x844b 0x408102040fe _ paddedOK18]
  decide +kernel

theorem chunkValue18_1 : scoreChunk 0x844b 1 = 1305039474566954280000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x844b 0x408102040fe _ paddedOK18]
  decide +kernel

theorem chunkValue18_2 : scoreChunk 0x844b 2 = -62412071779573915796431372800000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x844b 0x408102040fe _ paddedOK18]
  decide +kernel

theorem chunkValue18_3 : scoreChunk 0x844b 3 = 1221930921151272093946635528000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x844b 0x408102040fe _ paddedOK18]
  decide +kernel

theorem chunkValue18_4 : scoreChunk 0x844b 4 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x844b 0x408102040fe _ paddedOK18]
  decide +kernel

theorem chunkValue18_5 : scoreChunk 0x844b 5 = 730398019407652563266393740800000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x844b 0x408102040fe _ paddedOK18]
  decide +kernel

theorem chunkValue18_6 : scoreChunk 0x844b 6 = -2085475823562516169151861524800000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x844b 0x408102040fe _ paddedOK18]
  decide +kernel

theorem chunkValue18_7 : scoreChunk 0x844b 7 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x844b 0x408102040fe _ paddedOK18]
  decide +kernel

theorem chunkValue18_8 : scoreChunk 0x844b 8 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x844b 0x408102040fe _ paddedOK18]
  decide +kernel

theorem checked18 : compactScore 0x844b < 0 := by
  rw [← sumChunks, chunkValue18_0, chunkValue18_1, chunkValue18_2, chunkValue18_3, chunkValue18_4, chunkValue18_5, chunkValue18_6, chunkValue18_7, chunkValue18_8]
  decide +kernel

end Erdos23Certificate85To86Counted
