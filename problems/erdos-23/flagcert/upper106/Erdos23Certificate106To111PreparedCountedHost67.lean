import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked67_0 : scoreChunk 0x80473 0 = 43658054641927867817073600 := by
  decide +kernel

theorem checked67_1 : scoreChunk 0x80473 1 = -37558081418365728309012000 := by
  decide +kernel

theorem checked67_2 : scoreChunk 0x80473 2 = 6557542067165111370129600 := by
  decide +kernel

theorem checked67_3 : scoreChunk 0x80473 3 = -12004094268085878086820000 := by
  decide +kernel

theorem checked67_4 : scoreChunk 0x80473 4 = -653622557067353043261600 := by
  decide +kernel
theorem checked67 : computedScore 0x80473 < 0 := by
  rw [← sumChunks, checked67_0, checked67_1, checked67_2, checked67_3, checked67_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
