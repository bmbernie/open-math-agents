import Erdos23Certificate104To104Prepared17
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK19 : Erdos23Certificate104To104Prepared17.valid 0x1044b 0x808102060be = true := by
  decide +kernel

theorem checked19_0 : scoreChunk 0x1044b 0 = 91220802714074880000000000000 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x1044b 0x808102060be _ paddedOK19]
  decide +kernel

theorem checked19_1 : scoreChunk 0x1044b 1 = 459912346839477963508593146400 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x1044b 0x808102060be _ paddedOK19]
  decide +kernel

theorem checked19_2 : scoreChunk 0x1044b 2 = 90035353351859661969625987200 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x1044b 0x808102060be _ paddedOK19]
  decide +kernel

theorem checked19_3 : scoreChunk 0x1044b 3 = -893006172411978240000000000000 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x1044b 0x808102060be _ paddedOK19]
  decide +kernel

theorem checked19_4 : scoreChunk 0x1044b 4 = 0 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x1044b 0x808102060be _ paddedOK19]
  decide +kernel

theorem checked19_5 : scoreChunk 0x1044b 5 = -345202177761101893358312524800 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x1044b 0x808102060be _ paddedOK19]
  decide +kernel

theorem checked19_6 : scoreChunk 0x1044b 6 = 597029094775863177859476460800 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x1044b 0x808102060be _ paddedOK19]
  decide +kernel

theorem checked19 : computedScore 0x1044b < 0 := by
  rw [← sumChunks, checked19_0, checked19_1, checked19_2, checked19_3, checked19_4, checked19_5, checked19_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
