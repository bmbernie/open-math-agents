import Erdos23PinnedH7D10Grouped

namespace Erdos23PinnedH7D10Grouped

set_option maxRecDepth 15000
set_option maxHeartbeats 0

def window252 : List ℕ := [0xc500b, 0xc5014, 0xc5015, 0xc504b, 0xc5095, 0xc600b, 0xc6015, 0xc604b, 0xc6095, 0xc6125, 0xd0003, 0xd0803]

private theorem checked252 : score 0xc500b < 0 := by
  decide +kernel

private theorem checked253 : score 0xc5014 < 0 := by
  decide +kernel

private theorem checked254 : score 0xc5015 < 0 := by
  decide +kernel

private theorem checked255 : score 0xc504b < 0 := by
  decide +kernel

private theorem checked256 : score 0xc5095 < 0 := by
  decide +kernel

private theorem checked257 : score 0xc600b < 0 := by
  decide +kernel

private theorem checked258 : score 0xc6015 < 0 := by
  decide +kernel

private theorem checked259 : score 0xc604b < 0 := by
  decide +kernel

private theorem checked260 : score 0xc6095 < 0 := by
  decide +kernel

private theorem checked261 : score 0xc6125 < 0 := by
  decide +kernel

private theorem checked262 : score 0xd0003 < 0 := by
  decide +kernel

private theorem checked263 : score 0xd0803 < 0 := by
  decide +kernel

theorem checkedWindow252 (word : ℕ) (h : word ∈ window252) : score word < 0 := by
  simp only [window252, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked252
  · exact checked253
  · exact checked254
  · exact checked255
  · exact checked256
  · exact checked257
  · exact checked258
  · exact checked259
  · exact checked260
  · exact checked261
  · exact checked262
  · exact checked263

end Erdos23PinnedH7D10Grouped
