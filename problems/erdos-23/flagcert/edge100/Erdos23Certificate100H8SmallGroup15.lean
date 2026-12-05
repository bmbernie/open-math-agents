import DegreePrunedRootReplay

namespace Erdos23Certificate100H8SmallGroup15
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def group : EvaluatedRootGroup 25 8 100 100 :=
  EvaluatedRootGroup.plain ⟨5, 0xc, [
    (2994332891066092362679200, ⟨RootedGraphRow.ofMomentOneCompact (k := 5) (by decide) 0xc [(0x1, 5476), (0x2, 31813), (0x3, 33211), (0x4, -31813), (0x5, -23456), (0x8, -5476), (0xa, 23456), (0xc, -33211), (0x11, 4595), (0x12, 26693), (0x13, 32376), (0x14, -26693), (0x15, -22867), (0x18, -4595), (0x1a, 22867), (0x1c, -32376)], by decide⟩)
  ]⟩

end Erdos23Certificate100H8SmallGroup15
