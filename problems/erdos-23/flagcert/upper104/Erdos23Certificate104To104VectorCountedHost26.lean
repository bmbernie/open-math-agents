import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK26 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x2088b 0x10102030588e = true := by
  decide +kernel

theorem checked26_0 : scoreChunk 0x2088b 0 = -51136374749777856000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x2088b 0x10102030588e _ paddedOK26]
  decide +kernel

theorem checked26_1 : scoreChunk 0x2088b 1 = 461933427822503777270426419200 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x2088b 0x10102030588e _ paddedOK26]
  decide +kernel

theorem checked26_2 : scoreChunk 0x2088b 2 = 172648247483365019046874116000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x2088b 0x10102030588e _ paddedOK26]
  decide +kernel

theorem checked26_3 : scoreChunk 0x2088b 3 = -465419272035699001992508891200 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x2088b 0x10102030588e _ paddedOK26]
  decide +kernel

theorem checked26_4 : scoreChunk 0x2088b 4 = -22686660768906883729226584800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x2088b 0x10102030588e _ paddedOK26]
  decide +kernel

theorem checked26_5 : scoreChunk 0x2088b 5 = 27535031879438513550157329600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x2088b 0x10102030588e _ paddedOK26]
  decide +kernel

theorem checked26_6 : scoreChunk 0x2088b 6 = -122885151214602440485168300800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x2088b 0x10102030588e _ paddedOK26]
  decide +kernel

theorem checked26 : computedScore 0x2088b < 0 := by
  rw [← sumChunks, checked26_0, checked26_1, checked26_2, checked26_3, checked26_4, checked26_5, checked26_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
