import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked65_0 : scoreChunk 0x10473 0 = -9553117944667587469027200 := by
  decide +kernel

theorem checked65_1 : scoreChunk 0x10473 1 = -1990952811866337580466400 := by
  decide +kernel

theorem checked65_2 : scoreChunk 0x10473 2 = 931190884170694909838400 := by
  decide +kernel

theorem checked65_3 : scoreChunk 0x10473 3 = 11266300857597173289208800 := by
  decide +kernel

theorem checked65_4 : scoreChunk 0x10473 4 = -653622557067353043261600 := by
  decide +kernel
theorem checked65 : computedScore 0x10473 < 0 := by
  rw [← sumChunks, checked65_0, checked65_1, checked65_2, checked65_3, checked65_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
