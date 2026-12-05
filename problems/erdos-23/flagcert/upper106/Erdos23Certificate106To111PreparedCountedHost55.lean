import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked55_0 : scoreChunk 0x49b13 0 = 19432334046108875828011200 := by
  decide +kernel

theorem checked55_1 : scoreChunk 0x49b13 1 = -29767713845708733859795200 := by
  decide +kernel

theorem checked55_2 : scoreChunk 0x49b13 2 = 10335178242443762506348800 := by
  decide +kernel

theorem checked55_3 : scoreChunk 0x49b13 3 = 0 := by
  decide +kernel

theorem checked55_4 : scoreChunk 0x49b13 4 = 0 := by
  decide +kernel
theorem checked55 : computedScore 0x49b13 < 0 := by
  rw [← sumChunks, checked55_0, checked55_1, checked55_2, checked55_3, checked55_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
