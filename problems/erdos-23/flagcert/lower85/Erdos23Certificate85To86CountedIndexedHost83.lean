import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK83 : Erdos23Certificate85To86PaddedReplay.valid 0x1001b3 0x820060c64c86 = true := by
  decide +kernel

theorem chunkValue83_0 : scoreChunk 0x1001b3 0 = -86840991738414144000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x1001b3 0x820060c64c86 _ paddedOK83]
  decide +kernel

theorem chunkValue83_1 : scoreChunk 0x1001b3 1 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x1001b3 0x820060c64c86 _ paddedOK83]
  decide +kernel

theorem chunkValue83_2 : scoreChunk 0x1001b3 2 = -197962953064667885716392355200000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x1001b3 0x820060c64c86 _ paddedOK83]
  decide +kernel

theorem chunkValue83_3 : scoreChunk 0x1001b3 3 = -179450779865328093146518216800000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x1001b3 0x820060c64c86 _ paddedOK83]
  decide +kernel

theorem chunkValue83_4 : scoreChunk 0x1001b3 4 = 185584282973516037963635070480000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x1001b3 0x820060c64c86 _ paddedOK83]
  decide +kernel

theorem chunkValue83_5 : scoreChunk 0x1001b3 5 = -39455467043601917346260302080000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x1001b3 0x820060c64c86 _ paddedOK83]
  decide +kernel

theorem chunkValue83_6 : scoreChunk 0x1001b3 6 = -375382557602019441856914756840000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x1001b3 0x820060c64c86 _ paddedOK83]
  decide +kernel

theorem chunkValue83_7 : scoreChunk 0x1001b3 7 = 21975629014076794785748958400000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x1001b3 0x820060c64c86 _ paddedOK83]
  decide +kernel

theorem chunkValue83_8 : scoreChunk 0x1001b3 8 = -36142119963048593230482438000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x1001b3 0x820060c64c86 _ paddedOK83]
  decide +kernel

theorem checked83 : compactScore 0x1001b3 < 0 := by
  rw [← sumChunks, chunkValue83_0, chunkValue83_1, chunkValue83_2, chunkValue83_3, chunkValue83_4, chunkValue83_5, chunkValue83_6, chunkValue83_7, chunkValue83_8]
  decide +kernel

end Erdos23Certificate85To86Counted
