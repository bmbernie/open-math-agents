import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked72_0 : scoreChunk 0x2073 0 = -14912670804773258519280000 := by
  decide +kernel

theorem checked72_1 : scoreChunk 0x2073 1 = -1547103862705500598464000 := by
  decide +kernel

theorem checked72_2 : scoreChunk 0x2073 2 = 14476595085580336682716800 := by
  decide +kernel

theorem checked72_3 : scoreChunk 0x2073 3 = 1982978027361454764038400 := by
  decide +kernel

theorem checked72_4 : scoreChunk 0x2073 4 = 0 := by
  decide +kernel
theorem checked72 : computedScore 0x2073 < 0 := by
  rw [← sumChunks, checked72_0, checked72_1, checked72_2, checked72_3, checked72_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
