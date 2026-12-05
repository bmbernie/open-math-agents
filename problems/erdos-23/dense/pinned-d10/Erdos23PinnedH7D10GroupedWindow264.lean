import Erdos23PinnedH7D10Grouped

namespace Erdos23PinnedH7D10Grouped

set_option maxRecDepth 15000
set_option maxHeartbeats 0

def window264 : List ℕ := [0xd1003, 0xd2003, 0xd2803, 0xd3003, 0xd6003, 0xe0015, 0xe0095, 0xe0895, 0xe1015, 0xe1095, 0xe3080, 0xe3095]

private theorem checked264 : score 0xd1003 < 0 := by
  decide +kernel

private theorem checked265 : score 0xd2003 < 0 := by
  decide +kernel

private theorem checked266 : score 0xd2803 < 0 := by
  decide +kernel

private theorem checked267 : score 0xd3003 < 0 := by
  decide +kernel

private theorem checked268 : score 0xd6003 < 0 := by
  decide +kernel

private theorem checked269 : score 0xe0015 < 0 := by
  decide +kernel

private theorem checked270 : score 0xe0095 < 0 := by
  decide +kernel

private theorem checked271 : score 0xe0895 < 0 := by
  decide +kernel

private theorem checked272 : score 0xe1015 < 0 := by
  decide +kernel

private theorem checked273 : score 0xe1095 < 0 := by
  decide +kernel

private theorem checked274 : score 0xe3080 < 0 := by
  decide +kernel

private theorem checked275 : score 0xe3095 < 0 := by
  decide +kernel

theorem checkedWindow264 (word : ℕ) (h : word ∈ window264) : score word < 0 := by
  simp only [window264, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked264
  · exact checked265
  · exact checked266
  · exact checked267
  · exact checked268
  · exact checked269
  · exact checked270
  · exact checked271
  · exact checked272
  · exact checked273
  · exact checked274
  · exact checked275

end Erdos23PinnedH7D10Grouped
