import Erdos23Certificate104To104Prepared17
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK16 : Erdos23Certificate104To104Prepared17.valid 0x4b 0x1020409e = true := by
  decide +kernel

theorem checked16_0 : scoreChunk 0x4b 0 = 412399979444597760000000000000 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x4b 0x1020409e _ paddedOK16]
  decide +kernel

theorem checked16_1 : scoreChunk 0x4b 1 = -711531056030511245187664051200 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x4b 0x1020409e _ paddedOK16]
  decide +kernel

theorem checked16_2 : scoreChunk 0x4b 2 = 227806349277826647274405536000 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x4b 0x1020409e _ paddedOK16]
  decide +kernel

theorem checked16_3 : scoreChunk 0x4b 3 = -94216729267584000000000000000 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x4b 0x1020409e _ paddedOK16]
  decide +kernel

theorem checked16_4 : scoreChunk 0x4b 4 = 0 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x4b 0x1020409e _ paddedOK16]
  decide +kernel

theorem checked16_5 : scoreChunk 0x4b 5 = -574634350938616896315614688000 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x4b 0x1020409e _ paddedOK16]
  decide +kernel

theorem checked16_6 : scoreChunk 0x4b 6 = 740165077641272282332759641600 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x4b 0x1020409e _ paddedOK16]
  decide +kernel

theorem checked16 : computedScore 0x4b < 0 := by
  rw [← sumChunks, checked16_0, checked16_1, checked16_2, checked16_3, checked16_4, checked16_5, checked16_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
