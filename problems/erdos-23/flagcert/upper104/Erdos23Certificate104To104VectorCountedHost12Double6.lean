import Erdos23Certificate104To104PaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK12 : Erdos23Certificate104To104PaddedReplay.valid 0x80861 0x401410821092 = true := by
  decide +kernel

theorem checked12_6 : scoreChunk 0x80861 6 = 216907596171767321192422512000 := by
  rw [← Erdos23Certificate104To104PaddedReplay.scorePaddedChunk_eq 0x80861 0x401410821092 _ paddedOK12]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
