import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked68_0 : scoreChunk 0x180473 0 = 0 := by
  decide +kernel

theorem checked68_1 : scoreChunk 0x180473 1 = 7616935648858283245478400 := by
  decide +kernel

theorem checked68_2 : scoreChunk 0x180473 2 = 50631209600354952422025600 := by
  decide +kernel

theorem checked68_3 : scoreChunk 0x180473 3 = -58630907225576308465636800 := by
  decide +kernel

theorem checked68_4 : scoreChunk 0x180473 4 = 382560534729903558240000 := by
  decide +kernel
theorem checked68 : computedScore 0x180473 < 0 := by
  rw [← sumChunks, checked68_0, checked68_1, checked68_2, checked68_3, checked68_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
