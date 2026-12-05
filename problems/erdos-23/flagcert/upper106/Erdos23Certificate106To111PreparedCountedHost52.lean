import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked52_0 : scoreChunk 0x11b13 0 = -3529584939558060303211200 := by
  decide +kernel

theorem checked52_1 : scoreChunk 0x11b13 1 = 24224580895623079359612000 := by
  decide +kernel

theorem checked52_2 : scoreChunk 0x11b13 2 = -10012801910675161123828800 := by
  decide +kernel

theorem checked52_3 : scoreChunk 0x11b13 3 = -10028773016092444874570400 := by
  decide +kernel

theorem checked52_4 : scoreChunk 0x11b13 4 = -653622557067353043261600 := by
  decide +kernel
theorem checked52 : computedScore 0x11b13 < 0 := by
  rw [← sumChunks, checked52_0, checked52_1, checked52_2, checked52_3, checked52_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
