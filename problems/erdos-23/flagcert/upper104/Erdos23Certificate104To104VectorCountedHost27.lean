import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK27 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x108b 0x202028488e = true := by
  decide +kernel

theorem checked27_0 : scoreChunk 0x108b 0 = 66741961164500160000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x108b 0x202028488e _ paddedOK27]
  decide +kernel

theorem checked27_1 : scoreChunk 0x108b 1 = 86575857539119512551487561600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x108b 0x202028488e _ paddedOK27]
  decide +kernel

theorem checked27_2 : scoreChunk 0x108b 2 = 31987086896316879170208288000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x108b 0x202028488e _ paddedOK27]
  decide +kernel

theorem checked27_3 : scoreChunk 0x108b 3 = -204862629927458418309653767200 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x108b 0x202028488e _ paddedOK27]
  decide +kernel

theorem checked27_4 : scoreChunk 0x108b 4 = -157772155737222239363130103200 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x108b 0x202028488e _ paddedOK27]
  decide +kernel

theorem checked27_5 : scoreChunk 0x108b 5 = -99900217412392913075485833600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x108b 0x202028488e _ paddedOK27]
  decide +kernel

theorem checked27_6 : scoreChunk 0x108b 6 = 277219347482040730556999932800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x108b 0x202028488e _ paddedOK27]
  decide +kernel

theorem checked27 : computedScore 0x108b < 0 := by
  rw [← sumChunks, checked27_0, checked27_1, checked27_2, checked27_3, checked27_4, checked27_5, checked27_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
