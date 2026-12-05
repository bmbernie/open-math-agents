import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked14_0 : scoreChunk 0x3 0 = -11217139816928519730163200 := by
  decide +kernel

theorem checked14_1 : scoreChunk 0x3 1 = 15304771612514196918873600 := by
  decide +kernel

theorem checked14_2 : scoreChunk 0x3 2 = 0 := by
  decide +kernel

theorem checked14_3 : scoreChunk 0x3 3 = -4087833624131354161920000 := by
  decide +kernel

theorem checked14_4 : scoreChunk 0x3 4 = 0 := by
  decide +kernel
theorem checked14 : computedScore 0x3 < 0 := by
  rw [← sumChunks, checked14_0, checked14_1, checked14_2, checked14_3, checked14_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
