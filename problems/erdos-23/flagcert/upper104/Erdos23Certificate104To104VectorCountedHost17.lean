import Erdos23Certificate104To104Prepared17
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK17 : Erdos23Certificate104To104Prepared17.valid 0x44b 0x8102040be = true := by
  decide +kernel

theorem checked17_0 : scoreChunk 0x44b 0 = 352752533285201280000000000000 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x44b 0x8102040be _ paddedOK17]
  decide +kernel

theorem checked17_1 : scoreChunk 0x44b 1 = -996295085163748057892130511200 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x44b 0x8102040be _ paddedOK17]
  decide +kernel

theorem checked17_2 : scoreChunk 0x44b 2 = 263855952080003704408384320000 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x44b 0x8102040be _ paddedOK17]
  decide +kernel

theorem checked17_3 : scoreChunk 0x44b 3 = -423975281704128000000000000000 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x44b 0x8102040be _ paddedOK17]
  decide +kernel

theorem checked17_4 : scoreChunk 0x44b 4 = 0 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x44b 0x8102040be _ paddedOK17]
  decide +kernel

theorem checked17_5 : scoreChunk 0x44b 5 = 600099641910190245026760480000 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x44b 0x8102040be _ paddedOK17]
  decide +kernel

theorem checked17_6 : scoreChunk 0x44b 6 = 203551500207110071956664032000 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x44b 0x8102040be _ paddedOK17]
  decide +kernel

theorem checked17 : computedScore 0x44b < 0 := by
  rw [← sumChunks, checked17_0, checked17_1, checked17_2, checked17_3, checked17_4, checked17_5, checked17_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
