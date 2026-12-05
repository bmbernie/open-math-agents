import Erdos23PinnedH7D10Grouped

namespace Erdos23PinnedH7D10Grouped

set_option maxRecDepth 15000
set_option maxHeartbeats 0

def window216 : List ℕ := [0x9000b, 0x92b03, 0x93303, 0x9400b, 0xa0015, 0xa2803, 0xa2a00, 0xa2a03, 0xa3003, 0xa3093, 0xa3203, 0xa4015]

private theorem checked216 : score 0x9000b < 0 := by
  decide +kernel

private theorem checked217 : score 0x92b03 < 0 := by
  decide +kernel

private theorem checked218 : score 0x93303 < 0 := by
  decide +kernel

private theorem checked219 : score 0x9400b < 0 := by
  decide +kernel

private theorem checked220 : score 0xa0015 < 0 := by
  decide +kernel

private theorem checked221 : score 0xa2803 < 0 := by
  decide +kernel

private theorem checked222 : score 0xa2a00 < 0 := by
  decide +kernel

private theorem checked223 : score 0xa2a03 < 0 := by
  decide +kernel

private theorem checked224 : score 0xa3003 < 0 := by
  decide +kernel

private theorem checked225 : score 0xa3093 < 0 := by
  decide +kernel

private theorem checked226 : score 0xa3203 < 0 := by
  decide +kernel

private theorem checked227 : score 0xa4015 < 0 := by
  decide +kernel

theorem checkedWindow216 (word : ℕ) (h : word ∈ window216) : score word < 0 := by
  simp only [window216, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked216
  · exact checked217
  · exact checked218
  · exact checked219
  · exact checked220
  · exact checked221
  · exact checked222
  · exact checked223
  · exact checked224
  · exact checked225
  · exact checked226
  · exact checked227

end Erdos23PinnedH7D10Grouped
