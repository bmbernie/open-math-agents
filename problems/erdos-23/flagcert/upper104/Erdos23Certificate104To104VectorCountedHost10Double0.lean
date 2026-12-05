import Erdos23Certificate104To104PaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK10 : Erdos23Certificate104To104PaddedReplay.valid 0x861 0x1010821092 = true := by
  decide +kernel

theorem checked10_0 : scoreChunk 0x861 0 = 53308813204963008000000000000 := by
  rw [← Erdos23Certificate104To104PaddedReplay.scorePaddedChunk_eq 0x861 0x1010821092 _ paddedOK10]
  decide +kernel

theorem checked10_1 : scoreChunk 0x861 1 = -965598420994335567895621334400 := by
  rw [← Erdos23Certificate104To104PaddedReplay.scorePaddedChunk_eq 0x861 0x1010821092 _ paddedOK10]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
