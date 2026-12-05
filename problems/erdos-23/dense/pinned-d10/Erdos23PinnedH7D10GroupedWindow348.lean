import Erdos23PinnedH7D10Grouped

namespace Erdos23PinnedH7D10Grouped

set_option maxRecDepth 15000
set_option maxHeartbeats 0

def window348 : List ℕ := [0x120a03, 0x12220b, 0x122215, 0x126015, 0x13004b, 0x13200b, 0x13204b, 0x13600b, 0x140125, 0x14100b, 0x141015, 0x14108b]

private theorem checked348 : score 0x120a03 < 0 := by
  decide +kernel

private theorem checked349 : score 0x12220b < 0 := by
  decide +kernel

private theorem checked350 : score 0x122215 < 0 := by
  decide +kernel

private theorem checked351 : score 0x126015 < 0 := by
  decide +kernel

private theorem checked352 : score 0x13004b < 0 := by
  decide +kernel

private theorem checked353 : score 0x13200b < 0 := by
  decide +kernel

private theorem checked354 : score 0x13204b < 0 := by
  decide +kernel

private theorem checked355 : score 0x13600b < 0 := by
  decide +kernel

private theorem checked356 : score 0x140125 < 0 := by
  decide +kernel

private theorem checked357 : score 0x14100b < 0 := by
  decide +kernel

private theorem checked358 : score 0x141015 < 0 := by
  decide +kernel

private theorem checked359 : score 0x14108b < 0 := by
  decide +kernel

theorem checkedWindow348 (word : ℕ) (h : word ∈ window348) : score word < 0 := by
  simp only [window348, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked348
  · exact checked349
  · exact checked350
  · exact checked351
  · exact checked352
  · exact checked353
  · exact checked354
  · exact checked355
  · exact checked356
  · exact checked357
  · exact checked358
  · exact checked359

end Erdos23PinnedH7D10Grouped
