import Erdos23PinnedH7D10Grouped

namespace Erdos23PinnedH7D10Grouped

set_option maxRecDepth 15000
set_option maxHeartbeats 0

def window360 : List ℕ := [0x151003, 0x151203, 0x160095, 0x164000, 0x164001, 0x164095, 0x164800, 0x16484b, 0x164913, 0x164a04, 0x17004b, 0x174000]

private theorem checked360 : score 0x151003 < 0 := by
  decide +kernel

private theorem checked361 : score 0x151203 < 0 := by
  decide +kernel

private theorem checked362 : score 0x160095 < 0 := by
  decide +kernel

private theorem checked363 : score 0x164000 < 0 := by
  decide +kernel

private theorem checked364 : score 0x164001 < 0 := by
  decide +kernel

private theorem checked365 : score 0x164095 < 0 := by
  decide +kernel

private theorem checked366 : score 0x164800 < 0 := by
  decide +kernel

private theorem checked367 : score 0x16484b < 0 := by
  decide +kernel

private theorem checked368 : score 0x164913 < 0 := by
  decide +kernel

private theorem checked369 : score 0x164a04 < 0 := by
  decide +kernel

private theorem checked370 : score 0x17004b < 0 := by
  decide +kernel

private theorem checked371 : score 0x174000 < 0 := by
  decide +kernel

theorem checkedWindow360 (word : ℕ) (h : word ∈ window360) : score word < 0 := by
  simp only [window360, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked360
  · exact checked361
  · exact checked362
  · exact checked363
  · exact checked364
  · exact checked365
  · exact checked366
  · exact checked367
  · exact checked368
  · exact checked369
  · exact checked370
  · exact checked371

end Erdos23PinnedH7D10Grouped
