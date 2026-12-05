import Erdos23PinnedH7D10Grouped

namespace Erdos23PinnedH7D10Grouped

set_option maxRecDepth 15000
set_option maxHeartbeats 0

def window372 : List ℕ := [0x17404b, 0x180000, 0x180001, 0x180003, 0x180005, 0x18000b, 0x180015, 0x180025, 0x182000, 0x182001, 0x182003, 0x182004]

private theorem checked372 : score 0x17404b < 0 := by
  decide +kernel

private theorem checked373 : score 0x180000 < 0 := by
  decide +kernel

private theorem checked374 : score 0x180001 < 0 := by
  decide +kernel

private theorem checked375 : score 0x180003 < 0 := by
  decide +kernel

private theorem checked376 : score 0x180005 < 0 := by
  decide +kernel

private theorem checked377 : score 0x18000b < 0 := by
  decide +kernel

private theorem checked378 : score 0x180015 < 0 := by
  decide +kernel

private theorem checked379 : score 0x180025 < 0 := by
  decide +kernel

private theorem checked380 : score 0x182000 < 0 := by
  decide +kernel

private theorem checked381 : score 0x182001 < 0 := by
  decide +kernel

private theorem checked382 : score 0x182003 < 0 := by
  decide +kernel

private theorem checked383 : score 0x182004 < 0 := by
  decide +kernel

theorem checkedWindow372 (word : ℕ) (h : word ∈ window372) : score word < 0 := by
  simp only [window372, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked372
  · exact checked373
  · exact checked374
  · exact checked375
  · exact checked376
  · exact checked377
  · exact checked378
  · exact checked379
  · exact checked380
  · exact checked381
  · exact checked382
  · exact checked383

end Erdos23PinnedH7D10Grouped
