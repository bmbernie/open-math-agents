import Erdos23PinnedH7D10Grouped

namespace Erdos23PinnedH7D10Grouped

set_option maxRecDepth 15000
set_option maxHeartbeats 0

def window228 : List ℕ := [0xa4803, 0xa4a03, 0xa5003, 0xa5203, 0xa5283, 0xb000b, 0xb080b, 0xb0a0b, 0xb200b, 0xb220b, 0xb3803, 0xb3a03]

private theorem checked228 : score 0xa4803 < 0 := by
  decide +kernel

private theorem checked229 : score 0xa4a03 < 0 := by
  decide +kernel

private theorem checked230 : score 0xa5003 < 0 := by
  decide +kernel

private theorem checked231 : score 0xa5203 < 0 := by
  decide +kernel

private theorem checked232 : score 0xa5283 < 0 := by
  decide +kernel

private theorem checked233 : score 0xb000b < 0 := by
  decide +kernel

private theorem checked234 : score 0xb080b < 0 := by
  decide +kernel

private theorem checked235 : score 0xb0a0b < 0 := by
  decide +kernel

private theorem checked236 : score 0xb200b < 0 := by
  decide +kernel

private theorem checked237 : score 0xb220b < 0 := by
  decide +kernel

private theorem checked238 : score 0xb3803 < 0 := by
  decide +kernel

private theorem checked239 : score 0xb3a03 < 0 := by
  decide +kernel

theorem checkedWindow228 (word : ℕ) (h : word ∈ window228) : score word < 0 := by
  simp only [window228, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked228
  · exact checked229
  · exact checked230
  · exact checked231
  · exact checked232
  · exact checked233
  · exact checked234
  · exact checked235
  · exact checked236
  · exact checked237
  · exact checked238
  · exact checked239

end Erdos23PinnedH7D10Grouped
