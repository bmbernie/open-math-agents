import Erdos23Certificate104To104PaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK10 : Erdos23Certificate104To104PaddedReplay.valid 0x861 0x1010821092 = true := by
  decide +kernel

theorem checked10_6 : scoreChunk 0x861 6 = 239614380556555601495060870400 := by
  rw [← Erdos23Certificate104To104PaddedReplay.scorePaddedChunk_eq 0x861 0x1010821092 _ paddedOK10]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
