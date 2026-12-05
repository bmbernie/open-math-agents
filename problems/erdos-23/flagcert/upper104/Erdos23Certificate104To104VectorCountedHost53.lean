import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK53 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x31b13 0x1830c25c7486 = true := by
  decide +kernel

theorem checked53_0 : scoreChunk 0x31b13 0 = 2937972296685888000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x31b13 0x1830c25c7486 _ paddedOK53]
  decide +kernel

theorem checked53_1 : scoreChunk 0x31b13 1 = -3418501581064552946771808000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x31b13 0x1830c25c7486 _ paddedOK53]
  decide +kernel

theorem checked53_2 : scoreChunk 0x31b13 2 = 23320264712629595630945256000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x31b13 0x1830c25c7486 _ paddedOK53]
  decide +kernel

theorem checked53_3 : scoreChunk 0x31b13 3 = 95264874682306560000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x31b13 0x1830c25c7486 _ paddedOK53]
  decide +kernel

theorem checked53_4 : scoreChunk 0x31b13 4 = -1765350628621493760000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x31b13 0x1830c25c7486 _ paddedOK53]
  decide +kernel

theorem checked53_5 : scoreChunk 0x31b13 5 = 1679057573553434434564771459200 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x31b13 0x1830c25c7486 _ paddedOK53]
  decide +kernel

theorem checked53_6 : scoreChunk 0x31b13 6 = -31822316834944927868706729600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x31b13 0x1830c25c7486 _ paddedOK53]
  decide +kernel

theorem checked53 : computedScore 0x31b13 < 0 := by
  rw [← sumChunks, checked53_0, checked53_1, checked53_2, checked53_3, checked53_4, checked53_5, checked53_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
