import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked27_0 : scoreChunk 0x108b 0 = 12120696551744438506606800 := by
  decide +kernel

theorem checked27_1 : scoreChunk 0x108b 1 = -3579496745387533805976000 := by
  decide +kernel

theorem checked27_2 : scoreChunk 0x108b 2 = 2807013599788045128758400 := by
  decide +kernel

theorem checked27_3 : scoreChunk 0x108b 3 = -11348414835770513282390400 := by
  decide +kernel

theorem checked27_4 : scoreChunk 0x108b 4 = 0 := by
  decide +kernel
theorem checked27 : computedScore 0x108b < 0 := by
  rw [← sumChunks, checked27_0, checked27_1, checked27_2, checked27_3, checked27_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
