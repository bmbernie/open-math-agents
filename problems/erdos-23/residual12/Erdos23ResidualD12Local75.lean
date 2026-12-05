import Erdos23ResidualD12Local

namespace Erdos23Residual25D12
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 8192


private def targets888 : Array ℕ := #[]
private def witnesses888 : ℕ × ℕ := (0, 0x0)
private theorem source888 : table11.word 888 = 0x842206ccce5b3 := by decide +kernel
private theorem verified888 : checkLocalExtensions 11 26 0x842206ccce5b3 targets888 witnesses888 = true := by
  decide +kernel
private theorem indices888 : checkTargetIndices table12 targets888 [] = true := by
  decide +kernel
private theorem accepts888 : LocalRowAccepted (table11.word 888) :=
  acceptLocalRow source888 verified888 indices888

private def targets889 : Array ℕ := #[]
private def witnesses889 : ℕ × ℕ := (0, 0x0)
private theorem source889 : table11.word 889 = 0x882206ccce5b3 := by decide +kernel
private theorem verified889 : checkLocalExtensions 11 26 0x882206ccce5b3 targets889 witnesses889 = true := by
  decide +kernel
private theorem indices889 : checkTargetIndices table12 targets889 [] = true := by
  decide +kernel
private theorem accepts889 : LocalRowAccepted (table11.word 889) :=
  acceptLocalRow source889 verified889 indices889

private def targets890 : Array ℕ := #[]
private def witnesses890 : ℕ × ℕ := (0, 0x0)
private theorem source890 : table11.word 890 = 0x2022206ccce5b3 := by decide +kernel
private theorem verified890 : checkLocalExtensions 11 26 0x2022206ccce5b3 targets890 witnesses890 = true := by
  decide +kernel
private theorem indices890 : checkTargetIndices table12 targets890 [] = true := by
  decide +kernel
private theorem accepts890 : LocalRowAccepted (table11.word 890) :=
  acceptLocalRow source890 verified890 indices890

private def targets891 : Array ℕ := #[]
private def witnesses891 : ℕ × ℕ := (0, 0x0)
private theorem source891 : table11.word 891 = 0x2402206ccce5b3 := by decide +kernel
private theorem verified891 : checkLocalExtensions 11 26 0x2402206ccce5b3 targets891 witnesses891 = true := by
  decide +kernel
private theorem indices891 : checkTargetIndices table12 targets891 [] = true := by
  decide +kernel
private theorem accepts891 : LocalRowAccepted (table11.word 891) :=
  acceptLocalRow source891 verified891 indices891

private def targets892 : Array ℕ := #[]
private def witnesses892 : ℕ × ℕ := (0, 0x0)
private theorem source892 : table11.word 892 = 0x2802206ccce5b3 := by decide +kernel
private theorem verified892 : checkLocalExtensions 11 26 0x2802206ccce5b3 targets892 witnesses892 = true := by
  decide +kernel
private theorem indices892 : checkTargetIndices table12 targets892 [] = true := by
  decide +kernel
private theorem accepts892 : LocalRowAccepted (table11.word 892) :=
  acceptLocalRow source892 verified892 indices892

private def targets893 : Array ℕ := #[]
private def witnesses893 : ℕ × ℕ := (0, 0x0)
private theorem source893 : table11.word 893 = 0x6002206ccce5b3 := by decide +kernel
private theorem verified893 : checkLocalExtensions 11 26 0x6002206ccce5b3 targets893 witnesses893 = true := by
  decide +kernel
private theorem indices893 : checkTargetIndices table12 targets893 [] = true := by
  decide +kernel
private theorem accepts893 : LocalRowAccepted (table11.word 893) :=
  acceptLocalRow source893 verified893 indices893

private def targets894 : Array ℕ := #[0x2116020606ccce5b3, 0x2116200906ccce5b3, 0xce022206ccce5b3, 0x136022206ccce5b3, 0x236022206ccce5b3, 0x326022206ccce5b3, 0x4c6022206ccce5b3, 0x84e022206ccce5b3, 0x8c6022206ccce5b3, 0xb06022206ccce5b3, 0x180e022206ccce5b3, 0x1846022206ccce5b3, 0x1a06022206ccce5b3, 0x2126022206ccce5b3, 0x2216022206ccce5b3, 0x2226022206ccce5b3]
private def witnesses894 : ℕ × ℕ := (36, 0x9ab8365072140001049000009ab846507213000104880000ba8976243510000f04600000ba9876543210000f04440000ba9876543210000e04420000ba9876543210000d042400008ab9762435100000042200009ab8765042130001041800009ab876543210000004060000ba9846537210000b03800000ba9876543210000c03400000ba9876534210000b03100000ba9876543210000b03080000ba9876543210000a03010000ba8936274510000802900000ba8946273510000802880000ba8946237510000702810000ba8976243510000902440000ba8976243510000802180000ba8976234510000702110000ba8976243510000702090000ba9836574210000801900000ba9846573210000801880000ba9846537210000701810000ba9876543210000901600000ba9876543210000801180000ba9876534210000701110000ba9876543210000701090000ba9876543210000600980000ba9836574210000200910000ba9846573210000200890000ba9876543210000500640000ba8976243510000400620000ba9876543210000400460000ba9876543210000300260000ba987654321000020019)
private theorem source894 : table11.word 894 = 0x6022206ccce5b3 := by decide +kernel
private theorem verified894 : checkLocalExtensions 11 26 0x6022206ccce5b3 targets894 witnesses894 = true := by
  decide +kernel
private theorem indices894 : checkTargetIndices table12 targets894 [3023, 3053, 3056, 3057, 3058, 3059, 3060, 3061, 3062, 3063, 3064, 3065, 3066, 3067, 3068, 3069] = true := by
  decide +kernel
private theorem accepts894 : LocalRowAccepted (table11.word 894) :=
  acceptLocalRow source894 verified894 indices894

private def targets895 : Array ℕ := #[0x2216400606ccce5b3, 0x240e200906ccce5b3, 0x1a06022206ccce5b3, 0xce802206ccce5b3, 0x136802206ccce5b3, 0x236802206ccce5b3, 0x326802206ccce5b3, 0x84e802206ccce5b3, 0xb06802206ccce5b3, 0x1a06802206ccce5b3, 0x2126802206ccce5b3]
private def witnesses895 : ℕ × ℕ := (36, 0x9a8b530627410001049000009a8b540627310001048800009a8b54362701000104810000ba9876543210000a042400008ab9726435100000042200009a8b570624310001041800009a8b573624010001041100009a8b574623010001040900009ab875643210000004060000ab9846530217000203800000ba9876543210000903400000ab9876530214000203100000ab9876540213000203080000ab9876543210000203010000ba8936207514000702900000ba8946207513000702880000ba8946237510000702810000ba8976243510000802440000ba8976204513000702180000ba8976234510000702110000ba8976243510000702090000ba9836507214000701900000ba9846507213000701880000ba9846537210000701810000ba9876543210000801600000ba9876504213000701180000ba9876534210000701110000ba9876543210000701090000ba9806574213000300980000ba9836574210000300910000ba9846573210000300890000ba9876543210000600640000ba8976243510000500620000ba9876543210000500460000ba9876543210000400260000ba987654321000030019)
private theorem source895 : table11.word 895 = 0x6802206ccce5b3 := by decide +kernel
private theorem verified895 : checkLocalExtensions 11 26 0x6802206ccce5b3 targets895 witnesses895 = true := by
  decide +kernel
private theorem indices895 : checkTargetIndices table12 targets895 [3035, 3055, 3066, 3070, 3071, 3072, 3073, 3074, 3075, 3076, 3077] = true := by
  decide +kernel
private theorem accepts895 : LocalRowAccepted (table11.word 895) :=
  acceptLocalRow source895 verified895 indices895

private def targets896 : Array ℕ := #[]
private def witnesses896 : ℕ × ℕ := (0, 0x0)
private theorem source896 : table11.word 896 = 0x2026006ccce5b3 := by decide +kernel
private theorem verified896 : checkLocalExtensions 11 26 0x2026006ccce5b3 targets896 witnesses896 = true := by
  decide +kernel
private theorem indices896 : checkTargetIndices table12 targets896 [] = true := by
  decide +kernel
private theorem accepts896 : LocalRowAccepted (table11.word 896) :=
  acceptLocalRow source896 verified896 indices896

private def targets897 : Array ℕ := #[]
private def witnesses897 : ℕ × ℕ := (0, 0x0)
private theorem source897 : table11.word 897 = 0x2406006ccce5b3 := by decide +kernel
private theorem verified897 : checkLocalExtensions 11 26 0x2406006ccce5b3 targets897 witnesses897 = true := by
  decide +kernel
private theorem indices897 : checkTargetIndices table12 targets897 [] = true := by
  decide +kernel
private theorem accepts897 : LocalRowAccepted (table11.word 897) :=
  acceptLocalRow source897 verified897 indices897

private def targets898 : Array ℕ := #[]
private def witnesses898 : ℕ × ℕ := (0, 0x0)
private theorem source898 : table11.word 898 = 0x6006006ccce5b3 := by decide +kernel
private theorem verified898 : checkLocalExtensions 11 26 0x6006006ccce5b3 targets898 witnesses898 = true := by
  decide +kernel
private theorem indices898 : checkTargetIndices table12 targets898 [] = true := by
  decide +kernel
private theorem accepts898 : LocalRowAccepted (table11.word 898) :=
  acceptLocalRow source898 verified898 indices898

private def targets899 : Array ℕ := #[0x2306020606ccce5b3, 0x2306200906ccce5b3, 0x2226022206ccce5b3, 0xce026006ccce5b3, 0x136026006ccce5b3, 0x4c6026006ccce5b3, 0x84e026006ccce5b3, 0x8c6026006ccce5b3, 0xb06026006ccce5b3, 0x180e026006ccce5b3, 0x1846026006ccce5b3]
private def witnesses899 : ℕ × ℕ := (35, 0x9ab8365072140001049000009ab8465072130001048800008ab9721436500000046000009a8b751436200002044400009a8b752436100002044200009a8b761435200002042400009a8b762435100002042200009ab8765042130001041800009ab876543210000004060000ba9846537210000a03800000ba9876534210000a03100000ba9876543210000a03080000ba9876543210000903010000ba8932174650000702900000ba8942173650000702880000ba8942137650000602810000ba8972143650000702180000ba8972134650000602110000ba8972143650000602090000ba8972143650000802060000ba9836574210000701900000ba9846573210000701880000ba9846537210000601810000ba9876543210000801600000ba9876543210000701180000ba9876534210000601110000ba9876543210000601090000ba9876543210000500980000ba9836574210000300910000ba9846573210000300890000ba8971243650000400640000ba8972143650000400620000ba9875643210000400460000ba9876543210000400260000ba987654321000030019)
private theorem source899 : table11.word 899 = 0x6026006ccce5b3 := by decide +kernel
private theorem verified899 : checkLocalExtensions 11 26 0x6026006ccce5b3 targets899 witnesses899 = true := by
  decide +kernel
private theorem indices899 : checkTargetIndices table12 targets899 [3024, 3054, 3069, 3078, 3079, 3080, 3081, 3082, 3083, 3084, 3085] = true := by
  decide +kernel
private theorem accepts899 : LocalRowAccepted (table11.word 899) :=
  acceptLocalRow source899 verified899 indices899

theorem localBlock74 (i : ℕ) (hi : 888 ≤ i ∧ i < 900) :
    LocalRowAccepted (table11.word i) := by
  by_cases h888 : i = 888
  · rw [h888]; exact accepts888
  by_cases h889 : i = 889
  · rw [h889]; exact accepts889
  by_cases h890 : i = 890
  · rw [h890]; exact accepts890
  by_cases h891 : i = 891
  · rw [h891]; exact accepts891
  by_cases h892 : i = 892
  · rw [h892]; exact accepts892
  by_cases h893 : i = 893
  · rw [h893]; exact accepts893
  by_cases h894 : i = 894
  · rw [h894]; exact accepts894
  by_cases h895 : i = 895
  · rw [h895]; exact accepts895
  by_cases h896 : i = 896
  · rw [h896]; exact accepts896
  by_cases h897 : i = 897
  · rw [h897]; exact accepts897
  by_cases h898 : i = 898
  · rw [h898]; exact accepts898
  rw [show i = 899 by omega]; exact accepts899
end Erdos23Residual25D12
