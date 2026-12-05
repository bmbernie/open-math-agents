import Erdos23Certificate104To104PaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK9 : Erdos23Certificate104To104PaddedReplay.valid 0x20461 0x1008109200b2 = true := by
  decide +kernel

theorem checked9_0 : scoreChunk 0x20461 0 = 86345683973930304000000000000 := by
  rw [← Erdos23Certificate104To104PaddedReplay.scorePaddedChunk_eq 0x20461 0x1008109200b2 _ paddedOK9]
  decide +kernel

theorem checked9_1 : scoreChunk 0x20461 1 = 425160335585086971357834561600 := by
  rw [← Erdos23Certificate104To104PaddedReplay.scorePaddedChunk_eq 0x20461 0x1008109200b2 _ paddedOK9]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
