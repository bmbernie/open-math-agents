import Erdos23Certificate104To104Prepared17
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK15 : Erdos23Certificate104To104Prepared17.valid 0xb 0x20408e = true := by
  decide +kernel

theorem checked15_0 : scoreChunk 0xb 0 = 256388528694158784000000000000 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0xb 0x20408e _ paddedOK15]
  decide +kernel

theorem checked15_1 : scoreChunk 0xb 1 = -965200756820684968284129475200 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0xb 0x20408e _ paddedOK15]
  decide +kernel

theorem checked15_2 : scoreChunk 0xb 2 = 94139391180679490859687936000 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0xb 0x20408e _ paddedOK15]
  decide +kernel

theorem checked15_3 : scoreChunk 0xb 3 = 0 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0xb 0x20408e _ paddedOK15]
  decide +kernel

theorem checked15_4 : scoreChunk 0xb 4 = 0 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0xb 0x20408e _ paddedOK15]
  decide +kernel

theorem checked15_5 : scoreChunk 0xb 5 = 676666192189564341494705606400 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0xb 0x20408e _ paddedOK15]
  decide +kernel

theorem checked15_6 : scoreChunk 0xb 6 = -62004087555260982639021360000 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0xb 0x20408e _ paddedOK15]
  decide +kernel

theorem checked15 : computedScore 0xb < 0 := by
  rw [← sumChunks, checked15_0, checked15_1, checked15_2, checked15_3, checked15_4, checked15_5, checked15_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
