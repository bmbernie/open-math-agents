import Erdos23Certificate80To84Replay1
import Erdos23Certificate80To84Replay2
import Erdos23Certificate80To84Replay3
import Erdos23Certificate80To84Replay4
import Erdos23Certificate80To84Replay5
import Erdos23Certificate80To84Replay6
import Erdos23Certificate80To84Replay7
import Erdos23Certificate80To84Replay8
import Erdos23Certificate80To84Replay9
import Erdos23Certificate80To84Replay10
import Erdos23Certificate80To84Replay11
import Erdos23Certificate80To84Replay12
import Erdos23Certificate80To84Replay13
import Erdos23Certificate80To84Replay14
import Erdos23Certificate80To84Replay15
import Erdos23Certificate80To84Replay16
import Erdos23Certificate80To84Replay17
import Erdos23Certificate80To84Replay18
import Erdos23Certificate80To84Replay19

namespace Erdos23Certificate80To84
open Erdos23Enumeration
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem eliminates {A : AdjMatrix 25} (bad : CutObstruction 25 80 84 A) : False := by
  apply certificate_eliminates_obstruction (by decide) FlagHosts6.covered6
    ((groups.flatMap RootedRowGroup.plainRows).map fun (w, r) => (w, r.graphRow)) _ bad
  intro word hword
  rw [← computedScore_eq]
  have hosts : word = 0x0 ∨ word = 0x1 ∨ word = 0x21 ∨ word = 0x4021 ∨ word = 0x61 ∨ word = 0x461 ∨ word = 0x861 ∨ word = 0x1061 ∨ word = 0x3 ∨ word = 0xb ∨ word = 0x4b ∨ word = 0x44b ∨ word = 0x84b ∨ word = 0x8b ∨ word = 0x88b ∨ word = 0x108b ∨ word = 0x408b ∨ word = 0x13 ∨ word = 0x113 ∨ word = 0x2113 ∨ word = 0x6113 ∨ word = 0x313 ∨ word = 0x713 ∨ word = 0x1b13 ∨ word = 0x33 ∨ word = 0x4033 ∨ word = 0x73 ∨ word = 0x473 ∨ word = 0x873 ∨ word = 0x2073 ∨ word = 0x4073 ∨ word = 0x4873 ∨ word = 0x1b3 ∨ word = 0x5b3 ∨ word = 0x9b3 ∨ word = 0x19b3 ∨ word = 0x25b3 ∨ word = 0x65b3 := by
    simpa [FlagHosts6.masks6] using hword
  rcases hosts with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact host14
  · exact host15
  · exact host16
  · exact host17
  · exact host18
  · exact host19
  · exact host20
  · exact host21
  · exact host22
  · exact host23
  · exact host24
  · exact host25
  · exact host26
  · exact host27
  · exact host28
  · exact host29
  · exact host30
  · exact host31
  · exact host32
  · exact host33
  · exact host34
  · exact host35
  · exact host36
  · exact host37
end Erdos23Certificate80To84
