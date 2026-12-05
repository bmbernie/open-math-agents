import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK30 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x408b 0x822020488e = true := by
  decide +kernel

theorem checked30_0 : scoreChunk 0x408b 0 = -31506822935058240000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x408b 0x822020488e _ paddedOK30]
  decide +kernel

theorem checked30_1 : scoreChunk 0x408b 1 = -65538279869539888260167472000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x408b 0x822020488e _ paddedOK30]
  decide +kernel

theorem checked30_2 : scoreChunk 0x408b 2 = -272991162977519700952892253600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x408b 0x822020488e _ paddedOK30]
  decide +kernel

theorem checked30_3 : scoreChunk 0x408b 3 = -51532903836854134971321830400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x408b 0x822020488e _ paddedOK30]
  decide +kernel

theorem checked30_4 : scoreChunk 0x408b 4 = 46647215910240164433273074400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x408b 0x822020488e _ paddedOK30]
  decide +kernel

theorem checked30_5 : scoreChunk 0x408b 5 = 357046742158856115043728019200 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x408b 0x822020488e _ paddedOK30]
  decide +kernel

theorem checked30_6 : scoreChunk 0x408b 6 = 17864459622502153644532348800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x408b 0x822020488e _ paddedOK30]
  decide +kernel

theorem checked30 : computedScore 0x408b < 0 := by
  rw [← sumChunks, checked30_0, checked30_1, checked30_2, checked30_3, checked30_4, checked30_5, checked30_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
