import Erdos23PinnedH7D10Grouped

namespace Erdos23PinnedH7D10Grouped

set_option maxRecDepth 15000
set_option maxHeartbeats 0

def window168 : List ℕ := [0x71103, 0x71803, 0x7180b, 0x7184b, 0x7188b, 0x71a03, 0x7210b, 0x72203, 0x7220b, 0x72803, 0x72a03, 0x7308b]

private theorem checked168 : score 0x71103 < 0 := by
  decide +kernel

private theorem checked169 : score 0x71803 < 0 := by
  decide +kernel

private theorem checked170 : score 0x7180b < 0 := by
  decide +kernel

private theorem checked171 : score 0x7184b < 0 := by
  decide +kernel

private theorem checked172 : score 0x7188b < 0 := by
  decide +kernel

private theorem checked173 : score 0x71a03 < 0 := by
  decide +kernel

private theorem checked174 : score 0x7210b < 0 := by
  decide +kernel

private theorem checked175 : score 0x72203 < 0 := by
  decide +kernel

private theorem checked176 : score 0x7220b < 0 := by
  decide +kernel

private theorem checked177 : score 0x72803 < 0 := by
  decide +kernel

private theorem checked178 : score 0x72a03 < 0 := by
  decide +kernel

private theorem checked179 : score 0x7308b < 0 := by
  decide +kernel

theorem checkedWindow168 (word : ℕ) (h : word ∈ window168) : score word < 0 := by
  simp only [window168, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked168
  · exact checked169
  · exact checked170
  · exact checked171
  · exact checked172
  · exact checked173
  · exact checked174
  · exact checked175
  · exact checked176
  · exact checked177
  · exact checked178
  · exact checked179

end Erdos23PinnedH7D10Grouped
