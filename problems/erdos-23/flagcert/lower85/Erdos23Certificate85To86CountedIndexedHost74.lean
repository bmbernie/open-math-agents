import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK74 : Erdos23Certificate85To86PaddedReplay.valid 0x4073 0x8210c24496 = true := by
  decide +kernel

theorem chunkValue74_0 : scoreChunk 0x4073 0 = 171836668978011576000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x4073 0x8210c24496 _ paddedOK74]
  decide +kernel

theorem chunkValue74_1 : scoreChunk 0x4073 1 = 478479617095555152000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x4073 0x8210c24496 _ paddedOK74]
  decide +kernel

theorem chunkValue74_2 : scoreChunk 0x4073 2 = 98624289174103257514058672640000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x4073 0x8210c24496 _ paddedOK74]
  decide +kernel

theorem chunkValue74_3 : scoreChunk 0x4073 3 = -192937789206841665282436879200000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x4073 0x8210c24496 _ paddedOK74]
  decide +kernel

theorem chunkValue74_4 : scoreChunk 0x4073 4 = -199803549278266536778439251680000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x4073 0x8210c24496 _ paddedOK74]
  decide +kernel

theorem chunkValue74_5 : scoreChunk 0x4073 5 = -100604888420962821044640155280000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x4073 0x8210c24496 _ paddedOK74]
  decide +kernel

theorem chunkValue74_6 : scoreChunk 0x4073 6 = -222094511259547041961209764400000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x4073 0x8210c24496 _ paddedOK74]
  decide +kernel

theorem chunkValue74_7 : scoreChunk 0x4073 7 = 1165678188737360470425196020000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x4073 0x8210c24496 _ paddedOK74]
  decide +kernel

theorem chunkValue74_8 : scoreChunk 0x4073 8 = -34807802735168065057174473600000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x4073 0x8210c24496 _ paddedOK74]
  decide +kernel

theorem checked74 : compactScore 0x4073 < 0 := by
  rw [← sumChunks, chunkValue74_0, chunkValue74_1, chunkValue74_2, chunkValue74_3, chunkValue74_4, chunkValue74_5, chunkValue74_6, chunkValue74_7, chunkValue74_8]
  decide +kernel

end Erdos23Certificate85To86Counted
