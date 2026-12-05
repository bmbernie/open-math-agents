import Erdos23PinnedH7D10Grouped

namespace Erdos23PinnedH7D10Grouped

set_option maxRecDepth 15000
set_option maxHeartbeats 0

def window324 : List ℕ := [0x100003, 0x100005, 0x10000b, 0x100015, 0x100025, 0x10004b, 0x100095, 0x100125, 0x100200, 0x100201, 0x100203, 0x100204]

private theorem checked324 : score 0x100003 < 0 := by
  decide +kernel

private theorem checked325 : score 0x100005 < 0 := by
  decide +kernel

private theorem checked326 : score 0x10000b < 0 := by
  decide +kernel

private theorem checked327 : score 0x100015 < 0 := by
  decide +kernel

private theorem checked328 : score 0x100025 < 0 := by
  decide +kernel

private theorem checked329 : score 0x10004b < 0 := by
  decide +kernel

private theorem checked330 : score 0x100095 < 0 := by
  decide +kernel

private theorem checked331 : score 0x100125 < 0 := by
  decide +kernel

private theorem checked332 : score 0x100200 < 0 := by
  decide +kernel

private theorem checked333 : score 0x100201 < 0 := by
  decide +kernel

private theorem checked334 : score 0x100203 < 0 := by
  decide +kernel

private theorem checked335 : score 0x100204 < 0 := by
  decide +kernel

theorem checkedWindow324 (word : ℕ) (h : word ∈ window324) : score word < 0 := by
  simp only [window324, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked324
  · exact checked325
  · exact checked326
  · exact checked327
  · exact checked328
  · exact checked329
  · exact checked330
  · exact checked331
  · exact checked332
  · exact checked333
  · exact checked334
  · exact checked335

end Erdos23PinnedH7D10Grouped
