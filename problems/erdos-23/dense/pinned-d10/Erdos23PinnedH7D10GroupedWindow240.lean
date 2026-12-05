import Erdos23PinnedH7D10Grouped

namespace Erdos23PinnedH7D10Grouped

set_option maxRecDepth 15000
set_option maxHeartbeats 0

def window240 : List ℕ := [0xb400b, 0xb480b, 0xb4a0b, 0xb5803, 0xb5a03, 0xb6000, 0xb600b, 0xc0125, 0xc1125, 0xc2125, 0xc5000, 0xc5001]

private theorem checked240 : score 0xb400b < 0 := by
  decide +kernel

private theorem checked241 : score 0xb480b < 0 := by
  decide +kernel

private theorem checked242 : score 0xb4a0b < 0 := by
  decide +kernel

private theorem checked243 : score 0xb5803 < 0 := by
  decide +kernel

private theorem checked244 : score 0xb5a03 < 0 := by
  decide +kernel

private theorem checked245 : score 0xb6000 < 0 := by
  decide +kernel

private theorem checked246 : score 0xb600b < 0 := by
  decide +kernel

private theorem checked247 : score 0xc0125 < 0 := by
  decide +kernel

private theorem checked248 : score 0xc1125 < 0 := by
  decide +kernel

private theorem checked249 : score 0xc2125 < 0 := by
  decide +kernel

private theorem checked250 : score 0xc5000 < 0 := by
  decide +kernel

private theorem checked251 : score 0xc5001 < 0 := by
  decide +kernel

theorem checkedWindow240 (word : ℕ) (h : word ∈ window240) : score word < 0 := by
  simp only [window240, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked240
  · exact checked241
  · exact checked242
  · exact checked243
  · exact checked244
  · exact checked245
  · exact checked246
  · exact checked247
  · exact checked248
  · exact checked249
  · exact checked250
  · exact checked251

end Erdos23PinnedH7D10Grouped
