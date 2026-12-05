import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK43 : Erdos23Certificate85To86PaddedReplay.valid 0x100313 0x8200c2444486 = true := by
  decide +kernel

theorem chunkValue43_0 : scoreChunk 0x100313 0 = -183784483624230720000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x100313 0x8200c2444486 _ paddedOK43]
  decide +kernel

theorem chunkValue43_1 : scoreChunk 0x100313 1 = -515348732869130160000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x100313 0x8200c2444486 _ paddedOK43]
  decide +kernel

theorem chunkValue43_2 : scoreChunk 0x100313 2 = 7368165022858060841681184000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x100313 0x8200c2444486 _ paddedOK43]
  decide +kernel

theorem chunkValue43_3 : scoreChunk 0x100313 3 = -263092486224484160852220043200000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x100313 0x8200c2444486 _ paddedOK43]
  decide +kernel

theorem chunkValue43_4 : scoreChunk 0x100313 4 = 663803477908094113674302710800000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x100313 0x8200c2444486 _ paddedOK43]
  decide +kernel

theorem chunkValue43_5 : scoreChunk 0x100313 5 = 280025114300184181818141252000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x100313 0x8200c2444486 _ paddedOK43]
  decide +kernel

theorem chunkValue43_6 : scoreChunk 0x100313 6 = -69715524449452961462457274200000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x100313 0x8200c2444486 _ paddedOK43]
  decide +kernel

theorem chunkValue43_7 : scoreChunk 0x100313 7 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x100313 0x8200c2444486 _ paddedOK43]
  decide +kernel

theorem chunkValue43_8 : scoreChunk 0x100313 8 = 80602186329655579685721240000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x100313 0x8200c2444486 _ paddedOK43]
  decide +kernel

theorem checked43 : compactScore 0x100313 < 0 := by
  rw [← sumChunks, chunkValue43_0, chunkValue43_1, chunkValue43_2, chunkValue43_3, chunkValue43_4, chunkValue43_5, chunkValue43_6, chunkValue43_7, chunkValue43_8]
  decide +kernel

end Erdos23Certificate85To86Counted
