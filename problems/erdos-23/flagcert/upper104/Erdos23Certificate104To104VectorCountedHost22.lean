import Erdos23Certificate104To104Prepared17
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK22 : Erdos23Certificate104To104Prepared17.valid 0x2084b 0x10101030509e = true := by
  decide +kernel

theorem checked22_0 : scoreChunk 0x2084b 0 = 122067017961533568000000000000 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x2084b 0x10101030509e _ paddedOK22]
  decide +kernel

theorem checked22_1 : scoreChunk 0x2084b 1 = 91593587281971707282942222400 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x2084b 0x10101030509e _ paddedOK22]
  decide +kernel

theorem checked22_2 : scoreChunk 0x2084b 2 = 42355654832391909721180776000 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x2084b 0x10101030509e _ paddedOK22]
  decide +kernel

theorem checked22_3 : scoreChunk 0x2084b 3 = 730612354157738122339418688000 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x2084b 0x10101030509e _ paddedOK22]
  decide +kernel

theorem checked22_4 : scoreChunk 0x2084b 4 = -191995768712992795051813250400 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x2084b 0x10101030509e _ paddedOK22]
  decide +kernel

theorem checked22_5 : scoreChunk 0x2084b 5 = -96204985964345127337281475200 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x2084b 0x10101030509e _ paddedOK22]
  decide +kernel

theorem checked22_6 : scoreChunk 0x2084b 6 = -698438601651906114629268038400 := by
  rw [← Erdos23Certificate104To104Prepared17.scorePaddedChunk_eq 0x2084b 0x10101030509e _ paddedOK22]
  decide +kernel

theorem checked22 : computedScore 0x2084b < 0 := by
  rw [← sumChunks, checked22_0, checked22_1, checked22_2, checked22_3, checked22_4, checked22_5, checked22_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
