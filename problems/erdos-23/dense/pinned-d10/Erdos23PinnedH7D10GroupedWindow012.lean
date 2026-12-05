import Erdos23PinnedH7D10Grouped

namespace Erdos23PinnedH7D10Grouped

set_option maxRecDepth 15000
set_option maxHeartbeats 0

def window012 : List ℕ := [0x895, 0x1125, 0x2225, 0x4225, 0x844b, 0x10003, 0x1000b, 0x1004b, 0x1044b, 0x10895, 0x10a83, 0x11103]

private theorem checked012 : score 0x895 < 0 := by
  decide +kernel

private theorem checked013 : score 0x1125 < 0 := by
  decide +kernel

private theorem checked014 : score 0x2225 < 0 := by
  decide +kernel

private theorem checked015 : score 0x4225 < 0 := by
  decide +kernel

private theorem checked016 : score 0x844b < 0 := by
  decide +kernel

private theorem checked017 : score 0x10003 < 0 := by
  decide +kernel

private theorem checked018 : score 0x1000b < 0 := by
  decide +kernel

private theorem checked019 : score 0x1004b < 0 := by
  decide +kernel

private theorem checked020 : score 0x1044b < 0 := by
  decide +kernel

private theorem checked021 : score 0x10895 < 0 := by
  decide +kernel

private theorem checked022 : score 0x10a83 < 0 := by
  decide +kernel

private theorem checked023 : score 0x11103 < 0 := by
  decide +kernel

theorem checkedWindow012 (word : ℕ) (h : word ∈ window012) : score word < 0 := by
  simp only [window012, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked012
  · exact checked013
  · exact checked014
  · exact checked015
  · exact checked016
  · exact checked017
  · exact checked018
  · exact checked019
  · exact checked020
  · exact checked021
  · exact checked022
  · exact checked023

end Erdos23PinnedH7D10Grouped
