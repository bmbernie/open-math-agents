import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK28 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x4108b 0x20202828488e = true := by
  decide +kernel

theorem checked28_0 : scoreChunk 0x4108b 0 = 38587875354306432000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x4108b 0x20202828488e _ paddedOK28]
  decide +kernel

theorem checked28_1 : scoreChunk 0x4108b 1 = 188643123755966132144211196800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x4108b 0x20202828488e _ paddedOK28]
  decide +kernel

theorem checked28_2 : scoreChunk 0x4108b 2 = 0 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x4108b 0x20202828488e _ paddedOK28]
  decide +kernel

theorem checked28_3 : scoreChunk 0x4108b 3 = -408724813866696534928961301600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x4108b 0x20202828488e _ paddedOK28]
  decide +kernel

theorem checked28_4 : scoreChunk 0x4108b 4 = -11176387153228655217297900000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x4108b 0x20202828488e _ paddedOK28]
  decide +kernel

theorem checked28_5 : scoreChunk 0x4108b 5 = -525732776798792544411783091200 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x4108b 0x20202828488e _ paddedOK28]
  decide +kernel

theorem checked28_6 : scoreChunk 0x4108b 6 = 718392224377204420817312985600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x4108b 0x20202828488e _ paddedOK28]
  decide +kernel

theorem checked28 : computedScore 0x4108b < 0 := by
  rw [← sumChunks, checked28_0, checked28_1, checked28_2, checked28_3, checked28_4, checked28_5, checked28_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
