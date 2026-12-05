import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK25 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x88b 0x102020588e = true := by
  decide +kernel

theorem checked25_0 : scoreChunk 0x88b 0 = -89932717727233920000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x88b 0x102020588e _ paddedOK25]
  decide +kernel

theorem checked25_1 : scoreChunk 0x88b 1 = 1196883030240947584928528150400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x88b 0x102020588e _ paddedOK25]
  decide +kernel

theorem checked25_2 : scoreChunk 0x88b 2 = 63974173792633758340416576000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x88b 0x102020588e _ paddedOK25]
  decide +kernel

theorem checked25_3 : scoreChunk 0x88b 3 = -467280960272501760000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x88b 0x102020588e _ paddedOK25]
  decide +kernel

theorem checked25_4 : scoreChunk 0x88b 4 = 0 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x88b 0x102020588e _ paddedOK25]
  decide +kernel

theorem checked25_5 : scoreChunk 0x88b 5 = -545783866514369268284516371200 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x88b 0x102020588e _ paddedOK25]
  decide +kernel

theorem checked25_6 : scoreChunk 0x88b 6 = -157870416862293802622671161600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x88b 0x102020588e _ paddedOK25]
  decide +kernel

theorem checked25 : computedScore 0x88b < 0 := by
  rw [← sumChunks, checked25_0, checked25_1, checked25_2, checked25_3, checked25_4, checked25_5, checked25_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
