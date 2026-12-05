import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK85 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x85b3 0x40860c64ce6 = true := by
  decide +kernel

theorem checked85_0 : scoreChunk 0x85b3 0 = -163063028083253760000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x85b3 0x40860c64ce6 _ paddedOK85]
  decide +kernel

theorem checked85_1 : scoreChunk 0x85b3 1 = 694487694700800000000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x85b3 0x40860c64ce6 _ paddedOK85]
  decide +kernel

theorem checked85_2 : scoreChunk 0x85b3 2 = 1194334100640172800000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x85b3 0x40860c64ce6 _ paddedOK85]
  decide +kernel

theorem checked85_3 : scoreChunk 0x85b3 3 = -748018799938206720000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x85b3 0x40860c64ce6 _ paddedOK85]
  decide +kernel

theorem checked85_4 : scoreChunk 0x85b3 4 = 472437922597280640000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x85b3 0x40860c64ce6 _ paddedOK85]
  decide +kernel

theorem checked85_5 : scoreChunk 0x85b3 5 = -1685217902303260319284757913600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x85b3 0x40860c64ce6 _ paddedOK85]
  decide +kernel

theorem checked85_6 : scoreChunk 0x85b3 6 = 235029248732593130765640768000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x85b3 0x40860c64ce6 _ paddedOK85]
  decide +kernel

theorem checked85 : computedScore 0x85b3 < 0 := by
  rw [← sumChunks, checked85_0, checked85_1, checked85_2, checked85_3, checked85_4, checked85_5, checked85_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
