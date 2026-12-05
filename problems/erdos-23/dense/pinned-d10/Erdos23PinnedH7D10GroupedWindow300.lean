import Erdos23PinnedH7D10Grouped

namespace Erdos23PinnedH7D10Grouped

set_option maxRecDepth 15000
set_option maxHeartbeats 0

def window300 : List ℕ := [0xf044b, 0xf0803, 0xf080b, 0xf084b, 0xf1803, 0xf180b, 0xf184b, 0xf2003, 0xf2803, 0xf3803, 0xf384b, 0xf400b]

private theorem checked300 : score 0xf044b < 0 := by
  decide +kernel

private theorem checked301 : score 0xf0803 < 0 := by
  decide +kernel

private theorem checked302 : score 0xf080b < 0 := by
  decide +kernel

private theorem checked303 : score 0xf084b < 0 := by
  decide +kernel

private theorem checked304 : score 0xf1803 < 0 := by
  decide +kernel

private theorem checked305 : score 0xf180b < 0 := by
  decide +kernel

private theorem checked306 : score 0xf184b < 0 := by
  decide +kernel

private theorem checked307 : score 0xf2003 < 0 := by
  decide +kernel

private theorem checked308 : score 0xf2803 < 0 := by
  decide +kernel

private theorem checked309 : score 0xf3803 < 0 := by
  decide +kernel

private theorem checked310 : score 0xf384b < 0 := by
  decide +kernel

private theorem checked311 : score 0xf400b < 0 := by
  decide +kernel

theorem checkedWindow300 (word : ℕ) (h : word ∈ window300) : score word < 0 := by
  simp only [window300, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked300
  · exact checked301
  · exact checked302
  · exact checked303
  · exact checked304
  · exact checked305
  · exact checked306
  · exact checked307
  · exact checked308
  · exact checked309
  · exact checked310
  · exact checked311

end Erdos23PinnedH7D10Grouped
