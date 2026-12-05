import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK65 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x10473 0x80810c264b6 = true := by
  decide +kernel

theorem checked65_0 : scoreChunk 0x10473 0 = -116532530192010240000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x10473 0x80810c264b6 _ paddedOK65]
  decide +kernel

theorem checked65_1 : scoreChunk 0x10473 1 = 508809337935419837303077305600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x10473 0x80810c264b6 _ paddedOK65]
  decide +kernel

theorem checked65_2 : scoreChunk 0x10473 2 = -37784023569503245139409612000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x10473 0x80810c264b6 _ paddedOK65]
  decide +kernel

theorem checked65_3 : scoreChunk 0x10473 3 = -69934903787105280000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x10473 0x80810c264b6 _ paddedOK65]
  decide +kernel

theorem checked65_4 : scoreChunk 0x10473 4 = 0 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x10473 0x80810c264b6 _ paddedOK65]
  decide +kernel

theorem checked65_5 : scoreChunk 0x10473 5 = -293973099403020471305467780800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x10473 0x80810c264b6 _ paddedOK65]
  decide +kernel

theorem checked65_6 : scoreChunk 0x10473 6 = 9404458076555401036166035200 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x10473 0x80810c264b6 _ paddedOK65]
  decide +kernel

theorem checked65 : computedScore 0x10473 < 0 := by
  rw [← sumChunks, checked65_0, checked65_1, checked65_2, checked65_3, checked65_4, checked65_5, checked65_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
