import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK84 : Erdos23Certificate85To86PaddedReplay.valid 0x5b3 0x860c64ca6 = true := by
  decide +kernel

theorem chunkValue84_0 : scoreChunk 0x5b3 0 = -62487508401975888000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x5b3 0x860c64ca6 _ paddedOK84]
  decide +kernel

theorem chunkValue84_1 : scoreChunk 0x5b3 1 = 67493396355317856000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x5b3 0x860c64ca6 _ paddedOK84]
  decide +kernel

theorem chunkValue84_2 : scoreChunk 0x5b3 2 = 374263270752520582955985133440000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x5b3 0x860c64ca6 _ paddedOK84]
  decide +kernel

theorem chunkValue84_3 : scoreChunk 0x5b3 3 = -307173362105158119152317612800000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x5b3 0x860c64ca6 _ paddedOK84]
  decide +kernel

theorem chunkValue84_4 : scoreChunk 0x5b3 4 = 204839159341432183446500843760000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x5b3 0x860c64ca6 _ paddedOK84]
  decide +kernel

theorem chunkValue84_5 : scoreChunk 0x5b3 5 = -104420995159488028324710533280000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x5b3 0x860c64ca6 _ paddedOK84]
  decide +kernel

theorem chunkValue84_6 : scoreChunk 0x5b3 6 = -164376086574959104609969229640000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x5b3 0x860c64ca6 _ paddedOK84]
  decide +kernel

theorem chunkValue84_7 : scoreChunk 0x5b3 7 = -8280165262140003302040663000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x5b3 0x860c64ca6 _ paddedOK84]
  decide +kernel

theorem chunkValue84_8 : scoreChunk 0x5b3 8 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x5b3 0x860c64ca6 _ paddedOK84]
  decide +kernel

theorem checked84 : compactScore 0x5b3 < 0 := by
  rw [← sumChunks, chunkValue84_0, chunkValue84_1, chunkValue84_2, chunkValue84_3, chunkValue84_4, chunkValue84_5, chunkValue84_6, chunkValue84_7, chunkValue84_8]
  decide +kernel

end Erdos23Certificate85To86Counted
