import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK64 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x8473 0x40810c244f6 = true := by
  decide +kernel

theorem checked64_0 : scoreChunk 0x8473 0 = -141849320800682880000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x8473 0x40810c244f6 _ paddedOK64]
  decide +kernel

theorem checked64_1 : scoreChunk 0x8473 1 = 155861874012715875713175112800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x8473 0x40810c244f6 _ paddedOK64]
  decide +kernel

theorem checked64_2 : scoreChunk 0x8473 2 = 19101730436254703938111488000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x8473 0x40810c244f6 _ paddedOK64]
  decide +kernel

theorem checked64_3 : scoreChunk 0x8473 3 = -661115622711075840000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x8473 0x40810c244f6 _ paddedOK64]
  decide +kernel

theorem checked64_4 : scoreChunk 0x8473 4 = 0 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x8473 0x40810c244f6 _ paddedOK64]
  decide +kernel

theorem checked64_5 : scoreChunk 0x8473 5 = 1095672529773279394949545948800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x8473 0x40810c244f6 _ paddedOK64]
  decide +kernel

theorem checked64_6 : scoreChunk 0x8473 6 = -467681953291023134476670457600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x8473 0x40810c244f6 _ paddedOK64]
  decide +kernel

theorem checked64 : computedScore 0x8473 < 0 := by
  rw [← sumChunks, checked64_0, checked64_1, checked64_2, checked64_3, checked64_4, checked64_5, checked64_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
