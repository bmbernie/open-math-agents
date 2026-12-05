import Erdos23Certificate104To104Prepared17
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK14 : Erdos23Certificate104To104Prepared17.valid 0x3 0x4086 = true := by
  decide +kernel

theorem checked14_0 : scoreChunk 0x3 0 = 10906858106952192000000000000 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x3 0x4086 _ paddedOK14]
  decide +kernel

theorem checked14_1 : scoreChunk 0x3 1 = -52142391469523939560821028800 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x3 0x4086 _ paddedOK14]
  decide +kernel

theorem checked14_2 : scoreChunk 0x3 2 = 0 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x3 0x4086 _ paddedOK14]
  decide +kernel

theorem checked14_3 : scoreChunk 0x3 3 = 0 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x3 0x4086 _ paddedOK14]
  decide +kernel

theorem checked14_4 : scoreChunk 0x3 4 = 0 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x3 0x4086 _ paddedOK14]
  decide +kernel

theorem checked14_5 : scoreChunk 0x3 5 = -46896005927973672706394188800 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x3 0x4086 _ paddedOK14]
  decide +kernel

theorem checked14_6 : scoreChunk 0x3 6 = 88120791775395456607328198400 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x3 0x4086 _ paddedOK14]
  decide +kernel

theorem checked14 : computedScore 0x3 < 0 := by
  rw [← sumChunks, checked14_0, checked14_1, checked14_2, checked14_3, checked14_4, checked14_5, checked14_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
