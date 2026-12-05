import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked53_0 : scoreChunk 0x31b13 0 = 509084925468362762188800 := by
  decide +kernel

theorem checked53_1 : scoreChunk 0x31b13 1 = -2747472443077999646462400 := by
  decide +kernel

theorem checked53_2 : scoreChunk 0x31b13 2 = -650801052203976766353600 := by
  decide +kernel

theorem checked53_3 : scoreChunk 0x31b13 3 = 8670160692469382206651200 := by
  decide +kernel

theorem checked53_4 : scoreChunk 0x31b13 4 = -5781173684835985165804800 := by
  decide +kernel
theorem checked53 : computedScore 0x31b13 < 0 := by
  rw [← sumChunks, checked53_0, checked53_1, checked53_2, checked53_3, checked53_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
