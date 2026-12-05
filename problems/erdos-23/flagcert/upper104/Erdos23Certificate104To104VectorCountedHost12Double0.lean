import Erdos23Certificate104To104PaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK12 : Erdos23Certificate104To104PaddedReplay.valid 0x80861 0x401410821092 = true := by
  decide +kernel

theorem checked12_0 : scoreChunk 0x80861 0 = -9528769078722432000000000000 := by
  rw [← Erdos23Certificate104To104PaddedReplay.scorePaddedChunk_eq 0x80861 0x401410821092 _ paddedOK12]
  decide +kernel

theorem checked12_1 : scoreChunk 0x80861 1 = -476948197547193422706345043200 := by
  rw [← Erdos23Certificate104To104PaddedReplay.scorePaddedChunk_eq 0x80861 0x401410821092 _ paddedOK12]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
