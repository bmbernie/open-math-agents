import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK29 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x8108b 0x40242028488e = true := by
  decide +kernel

theorem checked29_0 : scoreChunk 0x8108b 0 = 40127246842193280000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x8108b 0x40242028488e _ paddedOK29]
  decide +kernel

theorem checked29_1 : scoreChunk 0x8108b 1 = -33927795564202863971356262400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x8108b 0x40242028488e _ paddedOK29]
  decide +kernel

theorem checked29_2 : scoreChunk 0x8108b 2 = 78969187691012124742439095200 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x8108b 0x40242028488e _ paddedOK29]
  decide +kernel

theorem checked29_3 : scoreChunk 0x8108b 3 = -185325758127790845337113818400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x8108b 0x40242028488e _ paddedOK29]
  decide +kernel

theorem checked29_4 : scoreChunk 0x8108b 4 = 99000525976644443814683697600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x8108b 0x40242028488e _ paddedOK29]
  decide +kernel

theorem checked29_5 : scoreChunk 0x8108b 5 = -206697567937272252890523936000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x8108b 0x40242028488e _ paddedOK29]
  decide +kernel

theorem checked29_6 : scoreChunk 0x8108b 6 = 207843405796458999771307488000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x8108b 0x40242028488e _ paddedOK29]
  decide +kernel

theorem checked29 : computedScore 0x8108b < 0 := by
  rw [← sumChunks, checked29_0, checked29_1, checked29_2, checked29_3, checked29_4, checked29_5, checked29_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
