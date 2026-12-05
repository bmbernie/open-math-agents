import Erdos23Certificate104To104PaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK9 : Erdos23Certificate104To104PaddedReplay.valid 0x20461 0x1008109200b2 = true := by
  decide +kernel

theorem checked9_4 : scoreChunk 0x20461 4 = 0 := by
  rw [← Erdos23Certificate104To104PaddedReplay.scorePaddedChunk_eq 0x20461 0x1008109200b2 _ paddedOK9]
  decide +kernel

theorem checked9_5 : scoreChunk 0x20461 5 = 512772503263125968197098086400 := by
  rw [← Erdos23Certificate104To104PaddedReplay.scorePaddedChunk_eq 0x20461 0x1008109200b2 _ paddedOK9]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
