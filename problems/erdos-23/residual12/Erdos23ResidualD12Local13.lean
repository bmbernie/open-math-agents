import Erdos23ResidualD12Local

namespace Erdos23Residual25D12
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 8192


private def targets144 : Array ℕ := #[0x3442882619c48a5b3, 0x3442842619c48a5b3, 0x3482882619c48a5b3]
private def witnesses144 : ℕ × ℕ := (3, 0xba9876543210000206900000ba9876543210000006880000ab896745230100010681)
private theorem source144 : table11.word 144 = 0x2882619c48a5b3 := by decide +kernel
private theorem verified144 : checkLocalExtensions 11 26 0x2882619c48a5b3 targets144 witnesses144 = true := by
  decide +kernel
private theorem indices144 : checkTargetIndices table12 targets144 [17, 134, 136] = true := by
  decide +kernel
private theorem accepts144 : LocalRowAccepted (table11.word 144) :=
  acceptLocalRow source144 verified144 indices144

private def targets145 : Array ℕ := #[0x3442842619c48a5b3, 0x3482882619c48a5b3, 0x3482c02619c48a5b3]
private def witnesses145 : ℕ × ℕ := (3, 0xba9876543210000206900000ab8967452301000106880000a8b36472590100000681)
private theorem source145 : table11.word 145 = 0x2c02619c48a5b3 := by decide +kernel
private theorem verified145 : checkLocalExtensions 11 26 0x2c02619c48a5b3 targets145 witnesses145 = true := by
  decide +kernel
private theorem indices145 : checkTargetIndices table12 targets145 [134, 136, 137] = true := by
  decide +kernel
private theorem accepts145 : LocalRowAccepted (table11.word 145) :=
  acceptLocalRow source145 verified145 indices145

private def targets146 : Array ℕ := #[0x3183094219e0499b3]
private def witnesses146 : ℕ × ℕ := (1, 0x24a68b30915700000780)
private theorem source146 : table11.word 146 = 0xc86219c48a5b3 := by decide +kernel
private theorem verified146 : checkLocalExtensions 11 26 0xc86219c48a5b3 targets146 witnesses146 = true := by
  decide +kernel
private theorem indices146 : checkTargetIndices table12 targets146 [65] = true := by
  decide +kernel
private theorem accepts146 : LocalRowAccepted (table11.word 146) :=
  acceptLocalRow source146 verified146 indices146

private def targets147 : Array ℕ := #[0x340a0c6219c48a5b3, 0x34420c6219c48a5b3]
private def witnesses147 : ℕ × ℕ := (3, 0xba9875634210000106900000ba9876543210000106880000ba987654321000000681)
private theorem source147 : table11.word 147 = 0x20c6219c48a5b3 := by decide +kernel
private theorem verified147 : checkLocalExtensions 11 26 0x20c6219c48a5b3 targets147 witnesses147 = true := by
  decide +kernel
private theorem indices147 : checkTargetIndices table12 targets147 [133, 135] = true := by
  decide +kernel
private theorem accepts147 : LocalRowAccepted (table11.word 147) :=
  acceptLocalRow source147 verified147 indices147

private def targets148 : Array ℕ := #[0x34420c6219c48a5b3, 0x3482486219c48a5b3, 0x3442486219c48a5b3]
private def witnesses148 : ℕ × ℕ := (3, 0xba9876543210000106900000ba9876543210000206880000ab892436570100000681)
private theorem source148 : table11.word 148 = 0x2486219c48a5b3 := by decide +kernel
private theorem verified148 : checkLocalExtensions 11 26 0x2486219c48a5b3 targets148 witnesses148 = true := by
  decide +kernel
private theorem indices148 : checkTargetIndices table12 targets148 [135, 138, 139] = true := by
  decide +kernel
private theorem accepts148 : LocalRowAccepted (table11.word 148) :=
  acceptLocalRow source148 verified148 indices148

private def targets149 : Array ℕ := #[0x310b044619e0499b3]
private def witnesses149 : ℕ × ℕ := (1, 0x76a49b52830100000702)
private theorem source149 : table11.word 149 = 0x1126419c48a5b3 := by decide +kernel
private theorem verified149 : checkLocalExtensions 11 26 0x1126419c48a5b3 targets149 witnesses149 = true := by
  decide +kernel
private theorem indices149 : checkTargetIndices table12 targets149 [22] = true := by
  decide +kernel
private theorem accepts149 : LocalRowAccepted (table11.word 149) :=
  acceptLocalRow source149 verified149 indices149

private def targets150 : Array ℕ := #[0x310b094219e0499b3]
private def witnesses150 : ℕ × ℕ := (1, 0x76a49b52803100000702)
private theorem source150 : table11.word 150 = 0x1306419c48a5b3 := by decide +kernel
private theorem verified150 : checkLocalExtensions 11 26 0x1306419c48a5b3 targets150 witnesses150 = true := by
  decide +kernel
private theorem indices150 : checkTargetIndices table12 targets150 [64] = true := by
  decide +kernel
private theorem accepts150 : LocalRowAccepted (table11.word 150) :=
  acceptLocalRow source150 verified150 indices150

private def targets151 : Array ℕ := #[0x340a0c6419c48a5b3, 0x34420c6419c48a5b3]
private def witnesses151 : ℕ × ℕ := (3, 0xba9875634210000106900000ba9876543210000106880000ba987654321000000681)
private theorem source151 : table11.word 151 = 0x20c6419c48a5b3 := by decide +kernel
private theorem verified151 : checkLocalExtensions 11 26 0x20c6419c48a5b3 targets151 witnesses151 = true := by
  decide +kernel
private theorem indices151 : checkTargetIndices table12 targets151 [140, 141] = true := by
  decide +kernel
private theorem accepts151 : LocalRowAccepted (table11.word 151) :=
  acceptLocalRow source151 verified151 indices151

private def targets152 : Array ℕ := #[0x340a0c6419c48a5b3, 0x3442c06419c48a5b3]
private def witnesses152 : ℕ × ℕ := (3, 0xba9875634210000106900000ba98765432100001068800008a4b3219765000000681)
private theorem source152 : table11.word 152 = 0x2c06419c48a5b3 := by decide +kernel
private theorem verified152 : checkLocalExtensions 11 26 0x2c06419c48a5b3 targets152 witnesses152 = true := by
  decide +kernel
private theorem indices152 : checkTargetIndices table12 targets152 [140, 142] = true := by
  decide +kernel
private theorem accepts152 : LocalRowAccepted (table11.word 152) :=
  acceptLocalRow source152 verified152 indices152

private def targets153 : Array ℕ := #[0x3442842619c48a5b3, 0x340a0c6419c48a5b3]
private def witnesses153 : ℕ × ℕ := (6, 0x8b4a321976500001056000003589174a2b0600000544000092a453786b010000054200004689173a2b0500000524000092a364785b01000005220000ab987654321000010506)
private theorem source153 : table11.word 153 = 0x5026419c48a5b3 := by decide +kernel
private theorem verified153 : checkLocalExtensions 11 26 0x5026419c48a5b3 targets153 witnesses153 = true := by
  decide +kernel
private theorem indices153 : checkTargetIndices table12 targets153 [134, 140] = true := by
  decide +kernel
private theorem accepts153 : LocalRowAccepted (table11.word 153) :=
  acceptLocalRow source153 verified153 indices153

private def targets154 : Array ℕ := #[0x3482882619c48a5b3, 0x3482c02619c48a5b3, 0x34420c6419c48a5b3, 0x3442c06419c48a5b3]
private def witnesses154 : ℕ × ℕ := (6, 0xab9876543210000305600000a7b195634820000105440000a9b2756348100001054200007a1b694583020000052400009a2b67458301000005220000ab987654321000020506)
private theorem source154 : table11.word 154 = 0x5106419c48a5b3 := by decide +kernel
private theorem verified154 : checkLocalExtensions 11 26 0x5106419c48a5b3 targets154 witnesses154 = true := by
  decide +kernel
private theorem indices154 : checkTargetIndices table12 targets154 [136, 137, 141, 142] = true := by
  decide +kernel
private theorem accepts154 : LocalRowAccepted (table11.word 154) :=
  acceptLocalRow source154 verified154 indices154

private def targets155 : Array ℕ := #[0x3303050619e0499b3, 0x310b094219e0499b3, 0x3183094219e0499b3]
private def witnesses155 : ℕ × ℕ := (5, 0x14768a30b25900020464000024968a30b1570002046200005932a87b46100001044600006942a87b351000010426000096247a51b30800000419)
private theorem source155 : table11.word 155 = 0x7006419c48a5b3 := by decide +kernel
private theorem verified155 : checkLocalExtensions 11 26 0x7006419c48a5b3 targets155 witnesses155 = true := by
  decide +kernel
private theorem indices155 : checkTargetIndices table12 targets155 [63, 64, 65] = true := by
  decide +kernel
private theorem accepts155 : LocalRowAccepted (table11.word 155) :=
  acceptLocalRow source155 verified155 indices155

theorem localBlock12 (i : ℕ) (hi : 144 ≤ i ∧ i < 156) :
    LocalRowAccepted (table11.word i) := by
  by_cases h144 : i = 144
  · rw [h144]; exact accepts144
  by_cases h145 : i = 145
  · rw [h145]; exact accepts145
  by_cases h146 : i = 146
  · rw [h146]; exact accepts146
  by_cases h147 : i = 147
  · rw [h147]; exact accepts147
  by_cases h148 : i = 148
  · rw [h148]; exact accepts148
  by_cases h149 : i = 149
  · rw [h149]; exact accepts149
  by_cases h150 : i = 150
  · rw [h150]; exact accepts150
  by_cases h151 : i = 151
  · rw [h151]; exact accepts151
  by_cases h152 : i = 152
  · rw [h152]; exact accepts152
  by_cases h153 : i = 153
  · rw [h153]; exact accepts153
  by_cases h154 : i = 154
  · rw [h154]; exact accepts154
  rw [show i = 155 by omega]; exact accepts155
end Erdos23Residual25D12
