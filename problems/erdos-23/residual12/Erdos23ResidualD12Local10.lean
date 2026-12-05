import Erdos23ResidualD12Local

namespace Erdos23Residual25D12
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 8192


private def targets108 : Array ℕ := #[0x3c00e07019e0499b3]
private def witnesses108 : ℕ × ℕ := (2, 0xa83b06129547000006840000a83b0621954700000682)
private theorem source108 : table11.word 108 = 0x2127046e0499b3 := by decide +kernel
private theorem verified108 : checkLocalExtensions 11 26 0x2127046e0499b3 targets108 witnesses108 = true := by
  decide +kernel
private theorem indices108 : checkTargetIndices table12 targets108 [25] = true := by
  decide +kernel
private theorem accepts108 : LocalRowAccepted (table11.word 108) :=
  acceptLocalRow source108 verified108 indices108

private def targets109 : Array ℕ := #[0x3c00e04619e0499b3]
private def witnesses109 : ℕ × ℕ := (2, 0xa90b76458213000005280000a90b7654821300000518)
private theorem source109 : table11.word 109 = 0x5027046e0499b3 := by decide +kernel
private theorem verified109 : checkLocalExtensions 11 26 0x5027046e0499b3 targets109 witnesses109 = true := by
  decide +kernel
private theorem indices109 : checkTargetIndices table12 targets109 [19] = true := by
  decide +kernel
private theorem accepts109 : LocalRowAccepted (table11.word 109) :=
  acceptLocalRow source109 verified109 indices109

private def targets110 : Array ℕ := #[0x3182128646e0499b3]
private def witnesses110 : ℕ × ℕ := (1, 0xba987654321000000630)
private theorem source110 : table11.word 110 = 0x2128646e0499b3 := by decide +kernel
private theorem verified110 : checkLocalExtensions 11 26 0x2128646e0499b3 targets110 witnesses110 = true := by
  decide +kernel
private theorem indices110 : checkTargetIndices table12 targets110 [21] = true := by
  decide +kernel
private theorem accepts110 : LocalRowAccepted (table11.word 110) :=
  acceptLocalRow source110 verified110 indices110

private def targets111 : Array ℕ := #[]
private def witnesses111 : ℕ × ℕ := (0, 0x0)
private theorem source111 : table11.word 111 = 0x2130946e0499b3 := by decide +kernel
private theorem verified111 : checkLocalExtensions 11 26 0x2130946e0499b3 targets111 witnesses111 = true := by
  decide +kernel
private theorem indices111 : checkTargetIndices table12 targets111 [] = true := by
  decide +kernel
private theorem accepts111 : LocalRowAccepted (table11.word 111) :=
  acceptLocalRow source111 verified111 indices111

private def targets112 : Array ℕ := #[]
private def witnesses112 : ℕ × ℕ := (0, 0x0)
private theorem source112 : table11.word 112 = 0x40d0946e0499b3 := by decide +kernel
private theorem verified112 : checkLocalExtensions 11 26 0x40d0946e0499b3 targets112 witnesses112 = true := by
  decide +kernel
private theorem indices112 : checkTargetIndices table12 targets112 [] = true := by
  decide +kernel
private theorem accepts112 : LocalRowAccepted (table11.word 112) :=
  acceptLocalRow source112 verified112 indices112

private def targets113 : Array ℕ := #[0x3182128646e0499b3, 0x33020c8919e0499b3]
private def witnesses113 : ℕ × ℕ := (4, 0xa95074b62831000105880000a95374b62801000105810000a95874b62301000104890000a9b87654321000000486)
private theorem source113 : table11.word 113 = 0x4610946e0499b3 := by decide +kernel
private theorem verified113 : checkLocalExtensions 11 26 0x4610946e0499b3 targets113 witnesses113 = true := by
  decide +kernel
private theorem indices113 : checkTargetIndices table12 targets113 [21, 61] = true := by
  decide +kernel
private theorem accepts113 : LocalRowAccepted (table11.word 113) :=
  acceptLocalRow source113 verified113 indices113

private def targets114 : Array ℕ := #[]
private def witnesses114 : ℕ × ℕ := (0, 0x0)
private theorem source114 : table11.word 114 = 0x4850946e0499b3 := by decide +kernel
private theorem verified114 : checkLocalExtensions 11 26 0x4850946e0499b3 targets114 witnesses114 = true := by
  decide +kernel
private theorem indices114 : checkTargetIndices table12 targets114 [] = true := by
  decide +kernel
private theorem accepts114 : LocalRowAccepted (table11.word 114) :=
  acceptLocalRow source114 verified114 indices114

private def targets115 : Array ℕ := #[]
private def witnesses115 : ℕ × ℕ := (0, 0x0)
private theorem source115 : table11.word 115 = 0x4a10946e0499b3 := by decide +kernel
private theorem verified115 : checkLocalExtensions 11 26 0x4a10946e0499b3 targets115 witnesses115 = true := by
  decide +kernel
private theorem indices115 : checkTargetIndices table12 targets115 [] = true := by
  decide +kernel
private theorem accepts115 : LocalRowAccepted (table11.word 115) :=
  acceptLocalRow source115 verified115 indices115

private def targets116 : Array ℕ := #[0x3182848619e0499b3, 0x3c00e07019e0499b3]
private def witnesses116 : ℕ × ℕ := (4, 0x9a3b67085214000005300000983a0621b5470001047000009a8b670352140000043800009a8b6730521400000431)
private theorem source116 : table11.word 116 = 0x5050946e0499b3 := by decide +kernel
private theorem verified116 : checkLocalExtensions 11 26 0x5050946e0499b3 targets116 witnesses116 = true := by
  decide +kernel
private theorem indices116 : checkTargetIndices table12 targets116 [23, 25] = true := by
  decide +kernel
private theorem accepts116 : LocalRowAccepted (table11.word 116) :=
  acceptLocalRow source116 verified116 indices116

private def targets117 : Array ℕ := #[0x1c0f026816d0a4873, 0x340a0c7019e0499b3, 0x33020c8919e0499b3, 0x3303048919e0499b3]
private def witnesses117 : ℕ × ℕ := (6, 0x482a517b3960000306600000582a417b39600003065000008a5b471293060001064400008a5b4721930600010642000021534b8a79600000063000008a5b7469230100020606)
private theorem source117 : table11.word 117 = 0x2128970e0499b3 := by decide +kernel
private theorem verified117 : checkLocalExtensions 11 26 0x2128970e0499b3 targets117 witnesses117 = true := by
  decide +kernel
private theorem indices117 : checkTargetIndices table12 targets117 [3, 26, 61, 62] = true := by
  decide +kernel
private theorem accepts117 : LocalRowAccepted (table11.word 117) :=
  acceptLocalRow source117 verified117 indices117

private def targets118 : Array ℕ := #[0x340a847019e0499b3, 0x3303048919e0499b3]
private def witnesses118 : ℕ × ℕ := (6, 0x482a1530b967000006600000582a1430b96700000650000013594287ba6000000644000023594187ba60000006420000392b016a58740001063000008a5b7469230100010606)
private theorem source118 : table11.word 118 = 0x3028970e0499b3 := by decide +kernel
private theorem verified118 : checkLocalExtensions 11 26 0x3028970e0499b3 targets118 witnesses118 = true := by
  decide +kernel
private theorem indices118 : checkTargetIndices table12 targets118 [27, 62] = true := by
  decide +kernel
private theorem accepts118 : LocalRowAccepted (table11.word 118) :=
  acceptLocalRow source118 verified118 indices118

private def targets119 : Array ℕ := #[0x3412c02919e0499b3, 0x3c00e04619e0499b3]
private def witnesses119 : ℕ × ℕ := (6, 0x856a4721b309000104890000937a0621b5480001047000000628973a5b140000043800003628970a5b140000043100004729865a3b100000042900005729864a3b1000000419)
private theorem source119 : table11.word 119 = 0x6048970e0499b3 := by decide +kernel
private theorem verified119 : checkLocalExtensions 11 26 0x6048970e0499b3 targets119 witnesses119 = true := by
  decide +kernel
private theorem indices119 : checkTargetIndices table12 targets119 [13, 19] = true := by
  decide +kernel
private theorem accepts119 : LocalRowAccepted (table11.word 119) :=
  acceptLocalRow source119 verified119 indices119

theorem localBlock9 (i : ℕ) (hi : 108 ≤ i ∧ i < 120) :
    LocalRowAccepted (table11.word i) := by
  by_cases h108 : i = 108
  · rw [h108]; exact accepts108
  by_cases h109 : i = 109
  · rw [h109]; exact accepts109
  by_cases h110 : i = 110
  · rw [h110]; exact accepts110
  by_cases h111 : i = 111
  · rw [h111]; exact accepts111
  by_cases h112 : i = 112
  · rw [h112]; exact accepts112
  by_cases h113 : i = 113
  · rw [h113]; exact accepts113
  by_cases h114 : i = 114
  · rw [h114]; exact accepts114
  by_cases h115 : i = 115
  · rw [h115]; exact accepts115
  by_cases h116 : i = 116
  · rw [h116]; exact accepts116
  by_cases h117 : i = 117
  · rw [h117]; exact accepts117
  by_cases h118 : i = 118
  · rw [h118]; exact accepts118
  rw [show i = 119 by omega]; exact accepts119
end Erdos23Residual25D12
