import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK69 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x873 0x1010c25496 = true := by
  decide +kernel

theorem checked69_0 : scoreChunk 0x873 0 = 22069019563690176000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x873 0x1010c25496 _ paddedOK69]
  decide +kernel

theorem checked69_1 : scoreChunk 0x873 1 = 301654711934593976249185910400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x873 0x1010c25496 _ paddedOK69]
  decide +kernel

theorem checked69_2 : scoreChunk 0x873 2 = -145828192724476597825893849600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x873 0x1010c25496 _ paddedOK69]
  decide +kernel

theorem checked69_3 : scoreChunk 0x873 3 = -228576456007764480000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x873 0x1010c25496 _ paddedOK69]
  decide +kernel

theorem checked69_4 : scoreChunk 0x873 4 = 0 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x873 0x1010c25496 _ paddedOK69]
  decide +kernel

theorem checked69_5 : scoreChunk 0x873 5 = 195568146341522036385867009600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x873 0x1010c25496 _ paddedOK69]
  decide +kernel

theorem checked69_6 : scoreChunk 0x873 6 = -144898001750587125573751680000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x873 0x1010c25496 _ paddedOK69]
  decide +kernel

theorem checked69 : computedScore 0x873 < 0 := by
  rw [← sumChunks, checked69_0, checked69_1, checked69_2, checked69_3, checked69_4, checked69_5, checked69_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
