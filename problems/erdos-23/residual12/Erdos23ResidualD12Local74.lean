import Erdos23ResidualD12Local

namespace Erdos23Residual25D12
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 8192


private def targets876 : Array ℕ := #[]
private def witnesses876 : ℕ × ℕ := (0, 0x0)
private theorem source876 : table11.word 876 = 0x2400606ccce5b3 := by decide +kernel
private theorem verified876 : checkLocalExtensions 11 26 0x2400606ccce5b3 targets876 witnesses876 = true := by
  decide +kernel
private theorem indices876 : checkTargetIndices table12 targets876 [] = true := by
  decide +kernel
private theorem accepts876 : LocalRowAccepted (table11.word 876) :=
  acceptLocalRow source876 verified876 indices876

private def targets877 : Array ℕ := #[]
private def witnesses877 : ℕ × ℕ := (0, 0x0)
private theorem source877 : table11.word 877 = 0x6000606ccce5b3 := by decide +kernel
private theorem verified877 : checkLocalExtensions 11 26 0x6000606ccce5b3 targets877 witnesses877 = true := by
  decide +kernel
private theorem indices877 : checkTargetIndices table12 targets877 [] = true := by
  decide +kernel
private theorem accepts877 : LocalRowAccepted (table11.word 877) :=
  acceptLocalRow source877 verified877 indices877

private def targets878 : Array ℕ := #[0xce020606ccce5b3, 0x136020606ccce5b3, 0x316020606ccce5b3, 0x4c6020606ccce5b3, 0x84e020606ccce5b3, 0x8c6020606ccce5b3, 0xb06020606ccce5b3, 0x180e020606ccce5b3, 0x1846020606ccce5b3, 0x1906020606ccce5b3, 0x2036020606ccce5b3, 0x20c6020606ccce5b3, 0x2116020606ccce5b3, 0x2306020606ccce5b3]
private def witnesses878 : ℕ × ℕ := (37, 0xba9836574210000b04900000ba9846573210000b04880000ba9876543210000d04600000ba9875643120000c04440000ba9875643210000c04420000ba9876543120000c04240000ba9876543210000c04220000ba9876543210000b04180000ba9876543210000a04060000ba9846537210000803800000ba9875643210000903400000ba9876543210000903200000ba9876534210000803100000ba9876543210000803080000ba9876543210000703010000ba8936574210000502900000ba8946573210000502880000ba8946537210000402810000ba8976543210000602600000ba8976543210000502180000ba8976534210000402110000ba8976543210000402090000ba9836574210000501900000ba9846573210000501880000ba9846537210000401810000ba9876543210000601600000ba9876543210000501180000ba9876534210000401110000ba9876543210000401090000ba9876543210000300980000ba9836574210000000910000ba9846573210000000890000ba9876543120000200640000ba9876543210000200620000ba9875643210000100460000ba9876543210000100260000ba987654321000000019)
private theorem source878 : table11.word 878 = 0x6020606ccce5b3 := by decide +kernel
private theorem verified878 : checkLocalExtensions 11 26 0x6020606ccce5b3 targets878 witnesses878 = true := by
  decide +kernel
private theorem indices878 : checkTargetIndices table12 targets878 [3011, 3012, 3013, 3014, 3015, 3016, 3017, 3018, 3019, 3020, 3021, 3022, 3023, 3024] = true := by
  decide +kernel
private theorem accepts878 : LocalRowAccepted (table11.word 878) :=
  acceptLocalRow source878 verified878 indices878

private def targets879 : Array ℕ := #[0x1906020606ccce5b3, 0xce400606ccce5b3, 0x136400606ccce5b3, 0x236400606ccce5b3, 0x316400606ccce5b3, 0x84e400606ccce5b3, 0xb06400606ccce5b3, 0x1906400606ccce5b3, 0x1a06400606ccce5b3, 0x2036400606ccce5b3, 0x204e400606ccce5b3, 0x2216400606ccce5b3]
private def witnesses879 : ℕ × ℕ := (37, 0xba9836507214000a04900000ba9846507213000a04880000ba9846537210000a04810000ba9876543120000b04440000ba9876543210000b04420000ba9876504213000a04180000ba9876534210000a04110000ba9876543210000a04090000ba9876543210000904060000ab9846530217000003800000ba9876543210000803400000ba9876543210000703200000ab9876530214000003100000ab9876540213000003080000ab9876543210000003010000ba8936507214000502900000ba8946507213000502880000ba8946537210000502810000ba8976543210000602600000ba8976504213000502180000ba8976534210000502110000ba8976543210000502090000ba9836507214000501900000ba9846507213000501880000ba9846537210000501810000ba9876543210000601600000ba9876504213000501180000ba9876534210000501110000ba9876543210000501090000ba9806574213000100980000ba9836574210000100910000ba9846573210000100890000ba9876543120000400640000ba9876543210000400620000ba9876543210000300460000ba9876543210000200260000ba987654321000010019)
private theorem source879 : table11.word 879 = 0x6400606ccce5b3 := by decide +kernel
private theorem verified879 : checkLocalExtensions 11 26 0x6400606ccce5b3 targets879 witnesses879 = true := by
  decide +kernel
private theorem indices879 : checkTargetIndices table12 targets879 [3020, 3025, 3026, 3027, 3028, 3029, 3030, 3031, 3032, 3033, 3034, 3035] = true := by
  decide +kernel
private theorem accepts879 : LocalRowAccepted (table11.word 879) :=
  acceptLocalRow source879 verified879 indices879

private def targets880 : Array ℕ := #[]
private def witnesses880 : ℕ × ℕ := (0, 0x0)
private theorem source880 : table11.word 880 = 0x220906ccce5b3 := by decide +kernel
private theorem verified880 : checkLocalExtensions 11 26 0x220906ccce5b3 targets880 witnesses880 = true := by
  decide +kernel
private theorem indices880 : checkTargetIndices table12 targets880 [] = true := by
  decide +kernel
private theorem accepts880 : LocalRowAccepted (table11.word 880) :=
  acceptLocalRow source880 verified880 indices880

private def targets881 : Array ℕ := #[]
private def witnesses881 : ℕ × ℕ := (0, 0x0)
private theorem source881 : table11.word 881 = 0xc00906ccce5b3 := by decide +kernel
private theorem verified881 : checkLocalExtensions 11 26 0xc00906ccce5b3 targets881 witnesses881 = true := by
  decide +kernel
private theorem indices881 : checkTargetIndices table12 targets881 [] = true := by
  decide +kernel
private theorem accepts881 : LocalRowAccepted (table11.word 881) :=
  acceptLocalRow source881 verified881 indices881

private def targets882 : Array ℕ := #[]
private def witnesses882 : ℕ × ℕ := (0, 0x0)
private theorem source882 : table11.word 882 = 0x2020906ccce5b3 := by decide +kernel
private theorem verified882 : checkLocalExtensions 11 26 0x2020906ccce5b3 targets882 witnesses882 = true := by
  decide +kernel
private theorem indices882 : checkTargetIndices table12 targets882 [] = true := by
  decide +kernel
private theorem accepts882 : LocalRowAccepted (table11.word 882) :=
  acceptLocalRow source882 verified882 indices882

private def targets883 : Array ℕ := #[]
private def witnesses883 : ℕ × ℕ := (0, 0x0)
private theorem source883 : table11.word 883 = 0x2200906ccce5b3 := by decide +kernel
private theorem verified883 : checkLocalExtensions 11 26 0x2200906ccce5b3 targets883 witnesses883 = true := by
  decide +kernel
private theorem indices883 : checkTargetIndices table12 targets883 [] = true := by
  decide +kernel
private theorem accepts883 : LocalRowAccepted (table11.word 883) :=
  acceptLocalRow source883 verified883 indices883

private def targets884 : Array ℕ := #[]
private def witnesses884 : ℕ × ℕ := (0, 0x0)
private theorem source884 : table11.word 884 = 0x2400906ccce5b3 := by decide +kernel
private theorem verified884 : checkLocalExtensions 11 26 0x2400906ccce5b3 targets884 witnesses884 = true := by
  decide +kernel
private theorem indices884 : checkTargetIndices table12 targets884 [] = true := by
  decide +kernel
private theorem accepts884 : LocalRowAccepted (table11.word 884) :=
  acceptLocalRow source884 verified884 indices884

private def targets885 : Array ℕ := #[]
private def witnesses885 : ℕ × ℕ := (0, 0x0)
private theorem source885 : table11.word 885 = 0x6000906ccce5b3 := by decide +kernel
private theorem verified885 : checkLocalExtensions 11 26 0x6000906ccce5b3 targets885 witnesses885 = true := by
  decide +kernel
private theorem indices885 : checkTargetIndices table12 targets885 [] = true := by
  decide +kernel
private theorem accepts885 : LocalRowAccepted (table11.word 885) :=
  acceptLocalRow source885 verified885 indices885

private def targets886 : Array ℕ := #[0x20c6020606ccce5b3, 0x204e400606ccce5b3, 0xce200906ccce5b3, 0x136200906ccce5b3, 0x316200906ccce5b3, 0x44e200906ccce5b3, 0x48e200906ccce5b3, 0x84e200906ccce5b3, 0x88e200906ccce5b3, 0xb06200906ccce5b3, 0xc0e200906ccce5b3, 0xc86200906ccce5b3, 0x1036200906ccce5b3, 0x1116200906ccce5b3, 0x1306200906ccce5b3, 0x1486200906ccce5b3, 0x1886200906ccce5b3, 0x1906200906ccce5b3, 0x1c06200906ccce5b3, 0x2116200906ccce5b3, 0x2306200906ccce5b3, 0x240e200906ccce5b3]
private def witnesses886 : ℕ × ℕ := (35, 0xba9876540213001504880000ba9876543210001504810000ba9876543210001404600000ba9875643120001304440000ba9875643210001304420000ba9876543120001304240000ba98765432100013042200008ab9674523010001040900009ab876530214000004060000ba9876543210001203800000ba9875643210001103400000ba9876543210001103200000ba9876543210001003100000ba9876543210000f02900000ba9876543210000e02600000ba9875643120000d02440000ba9875643210000d02420000ba9876543120000d02240000ba9876543210000d02220000ba9876543210000c02060000ba9876543210000b01900000ba9876540213000a01880000ba9876543210000a01810000ba9876543210000901600000ba9876540213000801180000ba9876543210000801110000ba9876543210000701090000ba9876540213000600980000ba9876543210000600910000ba9876543210000500890000ba9876543120000400640000ba9876543210000400620000ba9875643210000300460000ba9876543210000300260000ba987654321000020019)
private theorem source886 : table11.word 886 = 0x6200906ccce5b3 := by decide +kernel
private theorem verified886 : checkLocalExtensions 11 26 0x6200906ccce5b3 targets886 witnesses886 = true := by
  decide +kernel
private theorem indices886 : checkTargetIndices table12 targets886 [3022, 3034, 3036, 3037, 3038, 3039, 3040, 3041, 3042, 3043, 3044, 3045, 3046, 3047, 3048, 3049, 3050, 3051, 3052, 3053, 3054, 3055] = true := by
  decide +kernel
private theorem accepts886 : LocalRowAccepted (table11.word 886) :=
  acceptLocalRow source886 verified886 indices886

private def targets887 : Array ℕ := #[]
private def witnesses887 : ℕ × ℕ := (0, 0x0)
private theorem source887 : table11.word 887 = 0x482206ccce5b3 := by decide +kernel
private theorem verified887 : checkLocalExtensions 11 26 0x482206ccce5b3 targets887 witnesses887 = true := by
  decide +kernel
private theorem indices887 : checkTargetIndices table12 targets887 [] = true := by
  decide +kernel
private theorem accepts887 : LocalRowAccepted (table11.word 887) :=
  acceptLocalRow source887 verified887 indices887

theorem localBlock73 (i : ℕ) (hi : 876 ≤ i ∧ i < 888) :
    LocalRowAccepted (table11.word i) := by
  by_cases h876 : i = 876
  · rw [h876]; exact accepts876
  by_cases h877 : i = 877
  · rw [h877]; exact accepts877
  by_cases h878 : i = 878
  · rw [h878]; exact accepts878
  by_cases h879 : i = 879
  · rw [h879]; exact accepts879
  by_cases h880 : i = 880
  · rw [h880]; exact accepts880
  by_cases h881 : i = 881
  · rw [h881]; exact accepts881
  by_cases h882 : i = 882
  · rw [h882]; exact accepts882
  by_cases h883 : i = 883
  · rw [h883]; exact accepts883
  by_cases h884 : i = 884
  · rw [h884]; exact accepts884
  by_cases h885 : i = 885
  · rw [h885]; exact accepts885
  by_cases h886 : i = 886
  · rw [h886]; exact accepts886
  rw [show i = 887 by omega]; exact accepts887
end Erdos23Residual25D12
