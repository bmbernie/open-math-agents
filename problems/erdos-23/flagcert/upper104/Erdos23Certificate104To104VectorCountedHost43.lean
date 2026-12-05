import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK43 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x100313 0x8200c2444486 = true := by
  decide +kernel

theorem checked43_0 : scoreChunk 0x100313 0 = -94671853125474240000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x100313 0x8200c2444486 _ paddedOK43]
  decide +kernel

theorem checked43_1 : scoreChunk 0x100313 1 = 0 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x100313 0x8200c2444486 _ paddedOK43]
  decide +kernel

theorem checked43_2 : scoreChunk 0x100313 2 = 2714031309164992719389403840000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x100313 0x8200c2444486 _ paddedOK43]
  decide +kernel

theorem checked43_3 : scoreChunk 0x100313 3 = 0 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x100313 0x8200c2444486 _ paddedOK43]
  decide +kernel

theorem checked43_4 : scoreChunk 0x100313 4 = -4393787004650994691721028048000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x100313 0x8200c2444486 _ paddedOK43]
  decide +kernel

theorem checked43_5 : scoreChunk 0x100313 5 = 1694215549072160756021096640000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x100313 0x8200c2444486 _ paddedOK43]
  decide +kernel

theorem checked43_6 : scoreChunk 0x100313 6 = 80201265919377985649082816000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x100313 0x8200c2444486 _ paddedOK43]
  decide +kernel

theorem checked43 : computedScore 0x100313 < 0 := by
  rw [← sumChunks, checked43_0, checked43_1, checked43_2, checked43_3, checked43_4, checked43_5, checked43_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
