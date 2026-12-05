import Erdos23Certificate104To104PaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK10 : Erdos23Certificate104To104PaddedReplay.valid 0x861 0x1010821092 = true := by
  decide +kernel

theorem checked10_4 : scoreChunk 0x861 4 = 796525914985054342852736649600 := by
  rw [← Erdos23Certificate104To104PaddedReplay.scorePaddedChunk_eq 0x861 0x1010821092 _ paddedOK10]
  decide +kernel

theorem checked10_5 : scoreChunk 0x861 5 = 788373384490786099412516894400 := by
  rw [← Erdos23Certificate104To104PaddedReplay.scorePaddedChunk_eq 0x861 0x1010821092 _ paddedOK10]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
