import Erdos23PinnedH7D10Grouped

namespace Erdos23PinnedH7D10Grouped

set_option maxRecDepth 15000
set_option maxHeartbeats 0

def window408 : List ℕ := [0x1a2a03, 0x1b000b, 0x1b200b, 0x1b220b, 0x1c0000, 0x1c0001, 0x1c0003, 0x1c0005, 0x1c0125, 0x1c1125, 0x1d0003, 0x1d1003]

private theorem checked408 : score 0x1a2a03 < 0 := by
  decide +kernel

private theorem checked409 : score 0x1b000b < 0 := by
  decide +kernel

private theorem checked410 : score 0x1b200b < 0 := by
  decide +kernel

private theorem checked411 : score 0x1b220b < 0 := by
  decide +kernel

private theorem checked412 : score 0x1c0000 < 0 := by
  decide +kernel

private theorem checked413 : score 0x1c0001 < 0 := by
  decide +kernel

private theorem checked414 : score 0x1c0003 < 0 := by
  decide +kernel

private theorem checked415 : score 0x1c0005 < 0 := by
  decide +kernel

private theorem checked416 : score 0x1c0125 < 0 := by
  decide +kernel

private theorem checked417 : score 0x1c1125 < 0 := by
  decide +kernel

private theorem checked418 : score 0x1d0003 < 0 := by
  decide +kernel

private theorem checked419 : score 0x1d1003 < 0 := by
  decide +kernel

theorem checkedWindow408 (word : ℕ) (h : word ∈ window408) : score word < 0 := by
  simp only [window408, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked408
  · exact checked409
  · exact checked410
  · exact checked411
  · exact checked412
  · exact checked413
  · exact checked414
  · exact checked415
  · exact checked416
  · exact checked417
  · exact checked418
  · exact checked419

end Erdos23PinnedH7D10Grouped
