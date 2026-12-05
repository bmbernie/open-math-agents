import Erdos23ResidualD12Local

namespace Erdos23Residual25D12
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 8192


private def targets948 : Array ℕ := #[]
private def witnesses948 : ℕ × ℕ := (0, 0x0)
private theorem source948 : table11.word 948 = 0x400619ccce5b3 := by decide +kernel
private theorem verified948 : checkLocalExtensions 11 26 0x400619ccce5b3 targets948 witnesses948 = true := by
  decide +kernel
private theorem indices948 : checkTargetIndices table12 targets948 [] = true := by
  decide +kernel
private theorem accepts948 : LocalRowAccepted (table11.word 948) :=
  acceptLocalRow source948 verified948 indices948

private def targets949 : Array ℕ := #[0xce022206ccce5b3, 0x4c6022206ccce5b3, 0xce802206ccce5b3, 0x3800440619ccce5b3]
private def witnesses949 : ℕ × ℕ := (6, 0xba98765432100003070000008ba9465302170001068000008ba9765432100002064000008ba9765302140000061000008ba9765402130000060800008ba97654321000000601)
private theorem source949 : table11.word 949 = 0x440619ccce5b3 := by decide +kernel
private theorem verified949 : checkLocalExtensions 11 26 0x440619ccce5b3 targets949 witnesses949 = true := by
  decide +kernel
private theorem indices949 : checkTargetIndices table12 targets949 [3056, 3060, 3070, 3332] = true := by
  decide +kernel
private theorem accepts949 : LocalRowAccepted (table11.word 949) :=
  acceptLocalRow source949 verified949 indices949

private def targets950 : Array ℕ := #[0xce026006ccce5b3, 0x4c6026006ccce5b3, 0x3800c00619ccce5b3]
private def witnesses950 : ℕ × ℕ := (5, 0xba98765432100002070000008ba9465302170001068000008ba9765302140000061000008ba9765402130000060800008ba97654321000000601)
private theorem source950 : table11.word 950 = 0xc00619ccce5b3 := by decide +kernel
private theorem verified950 : checkLocalExtensions 11 26 0xc00619ccce5b3 targets950 witnesses950 = true := by
  decide +kernel
private theorem indices950 : checkTargetIndices table12 targets950 [3078, 3080, 3333] = true := by
  decide +kernel
private theorem accepts950 : LocalRowAccepted (table11.word 950) :=
  acceptLocalRow source950 verified950 indices950

private def targets951 : Array ℕ := #[]
private def witnesses951 : ℕ × ℕ := (0, 0x0)
private theorem source951 : table11.word 951 = 0x1000619ccce5b3 := by decide +kernel
private theorem verified951 : checkLocalExtensions 11 26 0x1000619ccce5b3 targets951 witnesses951 = true := by
  decide +kernel
private theorem indices951 : checkTargetIndices table12 targets951 [] = true := by
  decide +kernel
private theorem accepts951 : LocalRowAccepted (table11.word 951) :=
  acceptLocalRow source951 verified951 indices951

private def targets952 : Array ℕ := #[0x316200906ccce5b3, 0x48e200906ccce5b3, 0x3801020619ccce5b3]
private def witnesses952 : ℕ × ℕ := (5, 0xba98765432100002070000008b9a543627010000064000008b9a643527010000062000008ba9365472100001061000008ba94653721000010608)
private theorem source952 : table11.word 952 = 0x1020619ccce5b3 := by decide +kernel
private theorem verified952 : checkLocalExtensions 11 26 0x1020619ccce5b3 targets952 witnesses952 = true := by
  decide +kernel
private theorem indices952 : checkTargetIndices table12 targets952 [3038, 3040, 3334] = true := by
  decide +kernel
private theorem accepts952 : LocalRowAccepted (table11.word 952) :=
  acceptLocalRow source952 verified952 indices952

private def targets953 : Array ℕ := #[]
private def witnesses953 : ℕ × ℕ := (0, 0x0)
private theorem source953 : table11.word 953 = 0x2000619ccce5b3 := by decide +kernel
private theorem verified953 : checkLocalExtensions 11 26 0x2000619ccce5b3 targets953 witnesses953 = true := by
  decide +kernel
private theorem indices953 : checkTargetIndices table12 targets953 [] = true := by
  decide +kernel
private theorem accepts953 : LocalRowAccepted (table11.word 953) :=
  acceptLocalRow source953 verified953 indices953

private def targets954 : Array ℕ := #[0x300a040619ccce5b3, 0x3102040619ccce5b3, 0x3402040619ccce5b3]
private def witnesses954 : ℕ × ℕ := (6, 0xba9876543210000206800000ba9875643210000106400000ba9876543210000106200000ba9876530214000006100000ba9876540213000006080000ba987654321000000601)
private theorem source954 : table11.word 954 = 0x2040619ccce5b3 := by decide +kernel
private theorem verified954 : checkLocalExtensions 11 26 0x2040619ccce5b3 targets954 witnesses954 = true := by
  decide +kernel
private theorem indices954 : checkTargetIndices table12 targets954 [3335, 3336, 3337] = true := by
  decide +kernel
private theorem accepts954 : LocalRowAccepted (table11.word 954) :=
  acceptLocalRow source954 verified954 indices954

private def targets955 : Array ℕ := #[0x300a400619ccce5b3, 0x3202400619ccce5b3, 0x3402400619ccce5b3]
private def witnesses955 : ℕ × ℕ := (5, 0xba9876543210000206800000ba9876543210000106400000ba9876530214000006100000ba9876540213000006080000ba987654321000000601)
private theorem source955 : table11.word 955 = 0x2400619ccce5b3 := by decide +kernel
private theorem verified955 : checkLocalExtensions 11 26 0x2400619ccce5b3 targets955 witnesses955 = true := by
  decide +kernel
private theorem indices955 : checkTargetIndices table12 targets955 [3338, 3339, 3340] = true := by
  decide +kernel
private theorem accepts955 : LocalRowAccepted (table11.word 955) :=
  acceptLocalRow source955 verified955 indices955

private def targets956 : Array ℕ := #[0x300b000619ccce5b3, 0x3103000619ccce5b3]
private def witnesses956 : ℕ × ℕ := (5, 0xba9875643210000106400000ba9876543210000106200000ba9876530214000006100000ba9876540213000006080000ba987654321000000601)
private theorem source956 : table11.word 956 = 0x3000619ccce5b3 := by decide +kernel
private theorem verified956 : checkLocalExtensions 11 26 0x3000619ccce5b3 targets956 witnesses956 = true := by
  decide +kernel
private theorem indices956 : checkTargetIndices table12 targets956 [3341, 3342] = true := by
  decide +kernel
private theorem accepts956 : LocalRowAccepted (table11.word 956) :=
  acceptLocalRow source956 verified956 indices956

private def targets957 : Array ℕ := #[]
private def witnesses957 : ℕ × ℕ := (0, 0x0)
private theorem source957 : table11.word 957 = 0x4000619ccce5b3 := by decide +kernel
private theorem verified957 : checkLocalExtensions 11 26 0x4000619ccce5b3 targets957 witnesses957 = true := by
  decide +kernel
private theorem indices957 : checkTargetIndices table12 targets957 [] = true := by
  decide +kernel
private theorem accepts957 : LocalRowAccepted (table11.word 957) :=
  acceptLocalRow source957 verified957 indices957

private def targets958 : Array ℕ := #[0xce020606ccce5b3, 0xce200906ccce5b3, 0x48e200906ccce5b3, 0xce022206ccce5b3, 0xce026006ccce5b3, 0x300a040619ccce5b3, 0x300a400619ccce5b3, 0x300b000619ccce5b3]
private def witnesses958 : ℕ × ℕ := (14, 0xab9876543210000705800000ab9875643210000605400000ab9876543210000605200000ab9876543120000505040000ab98765432100005050200008ab9365072140002049000008ab9465072130002048800008ab9765432100004046000008ab9756431200003044400008ab9756432100003044200008ab9765431200003042400008ab9765432100003042200008ab9765042130001041800008ab97654321000000406)
private theorem source958 : table11.word 958 = 0x4020619ccce5b3 := by decide +kernel
private theorem verified958 : checkLocalExtensions 11 26 0x4020619ccce5b3 targets958 witnesses958 = true := by
  decide +kernel
private theorem indices958 : checkTargetIndices table12 targets958 [3011, 3036, 3040, 3056, 3078, 3335, 3338, 3341] = true := by
  decide +kernel
private theorem accepts958 : LocalRowAccepted (table11.word 958) :=
  acceptLocalRow source958 verified958 indices958

private def targets959 : Array ℕ := #[0xce400606ccce5b3, 0x136200906ccce5b3, 0x316200906ccce5b3, 0xce802206ccce5b3, 0x3102040619ccce5b3, 0x3202400619ccce5b3, 0x3103000619ccce5b3]
private def witnesses959 : ℕ × ℕ := (13, 0xab9876543210000605800000ab9875643210000505400000ab9876543120000405040000ab98765432100004050200008a9b630527410002049000008a9b640527310002048800008a9b643527010002048100008ab9756431200003044400008ab9756432100003044200008a9b670524310001041800008a9b673524010001041100008a9b674523010001040900008ab97654321000000406)
private theorem source959 : table11.word 959 = 0x4400619ccce5b3 := by decide +kernel
private theorem verified959 : checkLocalExtensions 11 26 0x4400619ccce5b3 targets959 witnesses959 = true := by
  decide +kernel
private theorem indices959 : checkTargetIndices table12 targets959 [3025, 3037, 3038, 3070, 3336, 3339, 3342] = true := by
  decide +kernel
private theorem accepts959 : LocalRowAccepted (table11.word 959) :=
  acceptLocalRow source959 verified959 indices959

theorem localBlock79 (i : ℕ) (hi : 948 ≤ i ∧ i < 960) :
    LocalRowAccepted (table11.word i) := by
  by_cases h948 : i = 948
  · rw [h948]; exact accepts948
  by_cases h949 : i = 949
  · rw [h949]; exact accepts949
  by_cases h950 : i = 950
  · rw [h950]; exact accepts950
  by_cases h951 : i = 951
  · rw [h951]; exact accepts951
  by_cases h952 : i = 952
  · rw [h952]; exact accepts952
  by_cases h953 : i = 953
  · rw [h953]; exact accepts953
  by_cases h954 : i = 954
  · rw [h954]; exact accepts954
  by_cases h955 : i = 955
  · rw [h955]; exact accepts955
  by_cases h956 : i = 956
  · rw [h956]; exact accepts956
  by_cases h957 : i = 957
  · rw [h957]; exact accepts957
  by_cases h958 : i = 958
  · rw [h958]; exact accepts958
  rw [show i = 959 by omega]; exact accepts959
end Erdos23Residual25D12
