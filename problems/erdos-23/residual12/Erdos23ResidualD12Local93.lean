import Erdos23ResidualD12Local

namespace Erdos23Residual25D12
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 8192


private def targets1104 : Array ℕ := #[]
private def witnesses1104 : ℕ × ℕ := (0, 0x0)
private theorem source1104 : table11.word 1104 = 0x4040166ccce5b3 := by decide +kernel
private theorem verified1104 : checkLocalExtensions 11 26 0x4040166ccce5b3 targets1104 witnesses1104 = true := by
  decide +kernel
private theorem indices1104 : checkTargetIndices table12 targets1104 [] = true := by
  decide +kernel
private theorem accepts1104 : LocalRowAccepted (table11.word 1104) :=
  acceptLocalRow source1104 verified1104 indices1104

private def targets1105 : Array ℕ := #[]
private def witnesses1105 : ℕ × ℕ := (0, 0x0)
private theorem source1105 : table11.word 1105 = 0x4100166ccce5b3 := by decide +kernel
private theorem verified1105 : checkLocalExtensions 11 26 0x4100166ccce5b3 targets1105 witnesses1105 = true := by
  decide +kernel
private theorem indices1105 : checkTargetIndices table12 targets1105 [] = true := by
  decide +kernel
private theorem accepts1105 : LocalRowAccepted (table11.word 1105) :=
  acceptLocalRow source1105 verified1105 indices1105

private def targets1106 : Array ℕ := #[]
private def witnesses1106 : ℕ × ℕ := (0, 0x0)
private theorem source1106 : table11.word 1106 = 0x40266ccce5b3 := by decide +kernel
private theorem verified1106 : checkLocalExtensions 11 26 0x40266ccce5b3 targets1106 witnesses1106 = true := by
  decide +kernel
private theorem indices1106 : checkTargetIndices table12 targets1106 [] = true := by
  decide +kernel
private theorem accepts1106 : LocalRowAccepted (table11.word 1106) :=
  acceptLocalRow source1106 verified1106 indices1106

private def targets1107 : Array ℕ := #[]
private def witnesses1107 : ℕ × ℕ := (0, 0x0)
private theorem source1107 : table11.word 1107 = 0x80266ccce5b3 := by decide +kernel
private theorem verified1107 : checkLocalExtensions 11 26 0x80266ccce5b3 targets1107 witnesses1107 = true := by
  decide +kernel
private theorem indices1107 : checkTargetIndices table12 targets1107 [] = true := by
  decide +kernel
private theorem accepts1107 : LocalRowAccepted (table11.word 1107) :=
  acceptLocalRow source1107 verified1107 indices1107

private def targets1108 : Array ℕ := #[]
private def witnesses1108 : ℕ × ℕ := (0, 0x0)
private theorem source1108 : table11.word 1108 = 0x4000266ccce5b3 := by decide +kernel
private theorem verified1108 : checkLocalExtensions 11 26 0x4000266ccce5b3 targets1108 witnesses1108 = true := by
  decide +kernel
private theorem indices1108 : checkTargetIndices table12 targets1108 [] = true := by
  decide +kernel
private theorem accepts1108 : LocalRowAccepted (table11.word 1108) :=
  acceptLocalRow source1108 verified1108 indices1108

private def targets1109 : Array ℕ := #[]
private def witnesses1109 : ℕ × ℕ := (0, 0x0)
private theorem source1109 : table11.word 1109 = 0x4080266ccce5b3 := by decide +kernel
private theorem verified1109 : checkLocalExtensions 11 26 0x4080266ccce5b3 targets1109 witnesses1109 = true := by
  decide +kernel
private theorem indices1109 : checkTargetIndices table12 targets1109 [] = true := by
  decide +kernel
private theorem accepts1109 : LocalRowAccepted (table11.word 1109) :=
  acceptLocalRow source1109 verified1109 indices1109

private def targets1110 : Array ℕ := #[]
private def witnesses1110 : ℕ × ℕ := (0, 0x0)
private theorem source1110 : table11.word 1110 = 0x666ccce5b3 := by decide +kernel
private theorem verified1110 : checkLocalExtensions 11 26 0x666ccce5b3 targets1110 witnesses1110 = true := by
  decide +kernel
private theorem indices1110 : checkTargetIndices table12 targets1110 [] = true := by
  decide +kernel
private theorem accepts1110 : LocalRowAccepted (table11.word 1110) :=
  acceptLocalRow source1110 verified1110 indices1110

private def targets1111 : Array ℕ := #[]
private def witnesses1111 : ℕ × ℕ := (0, 0x0)
private theorem source1111 : table11.word 1111 = 0x20666ccce5b3 := by decide +kernel
private theorem verified1111 : checkLocalExtensions 11 26 0x20666ccce5b3 targets1111 witnesses1111 = true := by
  decide +kernel
private theorem indices1111 : checkTargetIndices table12 targets1111 [] = true := by
  decide +kernel
private theorem accepts1111 : LocalRowAccepted (table11.word 1111) :=
  acceptLocalRow source1111 verified1111 indices1111

private def targets1112 : Array ℕ := #[]
private def witnesses1112 : ℕ × ℕ := (0, 0x0)
private theorem source1112 : table11.word 1112 = 0x40666ccce5b3 := by decide +kernel
private theorem verified1112 : checkLocalExtensions 11 26 0x40666ccce5b3 targets1112 witnesses1112 = true := by
  decide +kernel
private theorem indices1112 : checkTargetIndices table12 targets1112 [] = true := by
  decide +kernel
private theorem accepts1112 : LocalRowAccepted (table11.word 1112) :=
  acceptLocalRow source1112 verified1112 indices1112

private def targets1113 : Array ℕ := #[0x300c0666ccce5b3, 0x480c0666ccce5b3, 0x1100c0666ccce5b3, 0x3000c0666ccce5b3, 0x10080c0666ccce5b3, 0x11000c0666ccce5b3, 0x30000c0666ccce5b3, 0x30080c0666ccce5b3, 0x31000c0666ccce5b3]
private def witnesses1113 : ℕ × ℕ := (38, 0xba9746530218000707000000ba9846530217000706800000ba9875643210000806400000ba9876543210000806200000ba9876530214000706100000ba9876540213000706080000ba9876543210000706010000ba9876543210000606000000b9a746530218000405000000b9a846530217000404800000b9a875643210000504400000b9a876543210000504200000b9a876530214000404100000b9a876540213000404080000b9a876543210000404010000ba9746530218000403000000ba9846530217000402800000ba9875643210000502400000ba9876543210000502200000ba9876530214000402100000ba9876540213000402080000ba9876543210000402010000ba9436508217000101800000ba9736508214000101100000ba9746508213000101080000ba9746538210000101010000ba9836507214000100900000ba9846507213000100880000ba9846537210000100810000ba9876543210000300600000ba9875643120000200440000ba9875643210000200420000ba9876543120000200240000ba9876543210000200220000ba9876504213000100180000ba9876534210000100110000ba9876543210000100090000ba987654321000000006)
private theorem source1113 : table11.word 1113 = 0xc0666ccce5b3 := by decide +kernel
private theorem verified1113 : checkLocalExtensions 11 26 0xc0666ccce5b3 targets1113 witnesses1113 = true := by
  decide +kernel
private theorem indices1113 : checkTargetIndices table12 targets1113 [4692, 4693, 4694, 4695, 4696, 4697, 4698, 4699, 4700] = true := by
  decide +kernel
private theorem accepts1113 : LocalRowAccepted (table11.word 1113) :=
  acceptLocalRow source1113 verified1113 indices1113

private def targets1114 : Array ℕ := #[0x480c0666ccce5b3, 0x48120666ccce5b3, 0x88120666ccce5b3, 0x110120666ccce5b3, 0x300120666ccce5b3, 0x480120666ccce5b3, 0x1008120666ccce5b3, 0x1080120666ccce5b3, 0x1100120666ccce5b3, 0x2010120666ccce5b3, 0x2080120666ccce5b3, 0x2100120666ccce5b3, 0x3000120666ccce5b3, 0x3080120666ccce5b3, 0x3100120666ccce5b3]
private def witnesses1114 : ℕ × ℕ := (36, 0xba9746583210000d07000000ba9846573210000d06800000ba9875643210000e06400000ba9876543210000e06200000ba9876543210000d06100000ba9876543210000c06000000ba9746583210000a05000000ba9846573210000a04800000ba9875643210000b04400000ba9876543210000b04200000ba9876543210000a04100000ba9876543120000904040000ba9876543210000904020000ba9746583210000703000000ba9846573210000702800000ba9875643210000802400000ba9876543210000802200000ba9876543210000702100000ba9876540213000602080000ba9876543210000602010000ba9486573210000501800000ba9786543210000501100000ba9746580213000201080000ba9746583210000201010000ba9876543210000500900000ba9846570213000200880000ba9846573210000200810000ba9876543210000400600000ba9875643120000300440000ba9875643210000300420000ba9876543120000300240000ba9876543210000300220000ba9876540213000200180000ba9876543210000200110000ba9876543210000100090000ab987654321000000006)
private theorem source1114 : table11.word 1114 = 0x120666ccce5b3 := by decide +kernel
private theorem verified1114 : checkLocalExtensions 11 26 0x120666ccce5b3 targets1114 witnesses1114 = true := by
  decide +kernel
private theorem indices1114 : checkTargetIndices table12 targets1114 [4693, 4701, 4702, 4703, 4704, 4705, 4706, 4707, 4708, 4709, 4710, 4711, 4712, 4713, 4714] = true := by
  decide +kernel
private theorem accepts1114 : LocalRowAccepted (table11.word 1114) :=
  acceptLocalRow source1114 verified1114 indices1114

private def targets1115 : Array ℕ := #[]
private def witnesses1115 : ℕ × ℕ := (0, 0x0)
private theorem source1115 : table11.word 1115 = 0x400666ccce5b3 := by decide +kernel
private theorem verified1115 : checkLocalExtensions 11 26 0x400666ccce5b3 targets1115 witnesses1115 = true := by
  decide +kernel
private theorem indices1115 : checkTargetIndices table12 targets1115 [] = true := by
  decide +kernel
private theorem accepts1115 : LocalRowAccepted (table11.word 1115) :=
  acceptLocalRow source1115 verified1115 indices1115

theorem localBlock92 (i : ℕ) (hi : 1104 ≤ i ∧ i < 1116) :
    LocalRowAccepted (table11.word i) := by
  by_cases h1104 : i = 1104
  · rw [h1104]; exact accepts1104
  by_cases h1105 : i = 1105
  · rw [h1105]; exact accepts1105
  by_cases h1106 : i = 1106
  · rw [h1106]; exact accepts1106
  by_cases h1107 : i = 1107
  · rw [h1107]; exact accepts1107
  by_cases h1108 : i = 1108
  · rw [h1108]; exact accepts1108
  by_cases h1109 : i = 1109
  · rw [h1109]; exact accepts1109
  by_cases h1110 : i = 1110
  · rw [h1110]; exact accepts1110
  by_cases h1111 : i = 1111
  · rw [h1111]; exact accepts1111
  by_cases h1112 : i = 1112
  · rw [h1112]; exact accepts1112
  by_cases h1113 : i = 1113
  · rw [h1113]; exact accepts1113
  by_cases h1114 : i = 1114
  · rw [h1114]; exact accepts1114
  rw [show i = 1115 by omega]; exact accepts1115
end Erdos23Residual25D12
