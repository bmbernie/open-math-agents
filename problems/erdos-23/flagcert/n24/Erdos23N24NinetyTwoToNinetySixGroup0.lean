import ThresholdCutGroups

namespace Erdos23N24NinetyTwoToNinetySixGroup0
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 16000

def part0 : List (ℕ × {r : ThresholdRootedRow 24 8 92 96 48 //
    r.row.rootOrder = 6 ∧ r.row.word = 0x0}) := [
  (1961201371505789952000000000000, ⟨ThresholdRootedRow.ofLower (k := 6) (by decide) 0x0, rfl, rfl⟩),
  (28504207805440916934000000000000, ⟨ThresholdRootedRow.ofCut (k := 6) (by decide) (by decide) 0x0 0x3f 0x10101011717 0x0, rfl, rfl⟩)
]

def data : ThresholdRootedGroup 24 8 92 96 48 :=
  ⟨6, 0x0, [part0].flatten⟩

end Erdos23N24NinetyTwoToNinetySixGroup0
