import Erdos23SparseReplay1
import Erdos23SparseReplay2
import Erdos23SparseReplay3
import Erdos23SparseReplay4
import Erdos23SparseReplay5
import Erdos23SparseReplay6
import Erdos23SparseReplay7

namespace CheckFlagCertificate61To79
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 8192


theorem eliminates (A : AdjMatrix 25) (bad : CutObstruction 25 61 79 A) : False := by
  apply certificate_eliminates_obstruction (by decide) Erdos23FlagHosts.covered5
    ((groups.flatMap RootedRowGroup.plainRows).map fun (w, r) => (w, r.graphRow)) _ bad
  intro word hword
  rw [← groupedScoreExec_eq]
  have hosts : word = 0x0 ∨ word = 0x1 ∨ word = 0x21 ∨ word = 0x61 ∨ word = 0x3 ∨ word = 0xb ∨ word = 0x4b ∨ word = 0x8b ∨ word = 0x13 ∨ word = 0x113 ∨ word = 0x313 ∨ word = 0x33 ∨ word = 0x73 ∨ word = 0x1b3 := by
    simpa [Erdos23FlagHosts.masks5] using hword
  rcases hosts with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host0
  · exact host1
  · exact host2
  · exact host3
  · exact host4
  · exact host5
  · exact host6
  · exact host7
  · exact host8
  · exact host9
  · exact host10
  · exact host11
  · exact host12
  · exact host13

end CheckFlagCertificate61To79
