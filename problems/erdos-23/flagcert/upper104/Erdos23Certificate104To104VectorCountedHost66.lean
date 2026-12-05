import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK66 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x40473 0x200818c244b6 = true := by
  decide +kernel

theorem checked66_0 : scoreChunk 0x40473 0 = -258435739971186624000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x40473 0x200818c244b6 _ paddedOK66]
  decide +kernel

theorem checked66_1 : scoreChunk 0x40473 1 = -374935155025179985600912732800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x40473 0x200818c244b6 _ paddedOK66]
  decide +kernel

theorem checked66_2 : scoreChunk 0x40473 2 = -154696567559107106922015211200 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x40473 0x200818c244b6 _ paddedOK66]
  decide +kernel

theorem checked66_3 : scoreChunk 0x40473 3 = -69343829844947068454319830400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x40473 0x200818c244b6 _ paddedOK66]
  decide +kernel

theorem checked66_4 : scoreChunk 0x40473 4 = 0 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x40473 0x200818c244b6 _ paddedOK66]
  decide +kernel

theorem checked66_5 : scoreChunk 0x40473 5 = 437015493309401473166013283200 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x40473 0x200818c244b6 _ paddedOK66]
  decide +kernel

theorem checked66_6 : scoreChunk 0x40473 6 = 420385036149330926382315129600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x40473 0x200818c244b6 _ paddedOK66]
  decide +kernel

theorem checked66 : computedScore 0x40473 < 0 := by
  rw [← sumChunks, checked66_0, checked66_1, checked66_2, checked66_3, checked66_4, checked66_5, checked66_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
