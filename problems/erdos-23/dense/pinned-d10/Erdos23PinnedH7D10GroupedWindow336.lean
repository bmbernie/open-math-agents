import Erdos23PinnedH7D10Grouped

namespace Erdos23PinnedH7D10Grouped

set_option maxRecDepth 15000
set_option maxHeartbeats 0

def window336 : List ℕ := [0x100205, 0x100225, 0x104225, 0x11004b, 0x111103, 0x111123, 0x111283, 0x11500b, 0x115283, 0x120095, 0x120803, 0x120913]

private theorem checked336 : score 0x100205 < 0 := by
  decide +kernel

private theorem checked337 : score 0x100225 < 0 := by
  decide +kernel

private theorem checked338 : score 0x104225 < 0 := by
  decide +kernel

private theorem checked339 : score 0x11004b < 0 := by
  decide +kernel

private theorem checked340 : score 0x111103 < 0 := by
  decide +kernel

private theorem checked341 : score 0x111123 < 0 := by
  decide +kernel

private theorem checked342 : score 0x111283 < 0 := by
  decide +kernel

private theorem checked343 : score 0x11500b < 0 := by
  decide +kernel

private theorem checked344 : score 0x115283 < 0 := by
  decide +kernel

private theorem checked345 : score 0x120095 < 0 := by
  decide +kernel

private theorem checked346 : score 0x120803 < 0 := by
  decide +kernel

private theorem checked347 : score 0x120913 < 0 := by
  decide +kernel

theorem checkedWindow336 (word : ℕ) (h : word ∈ window336) : score word < 0 := by
  simp only [window336, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked336
  · exact checked337
  · exact checked338
  · exact checked339
  · exact checked340
  · exact checked341
  · exact checked342
  · exact checked343
  · exact checked344
  · exact checked345
  · exact checked346
  · exact checked347

end Erdos23PinnedH7D10Grouped
