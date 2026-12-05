import Erdos23ResidualD12Local

namespace Erdos23Residual25D12
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 8192


private def targets936 : Array ℕ := #[0x1c8738970e0499b3, 0x936c0861992365b3, 0xb02c10906ccce5b3, 0x2032c10906ccce5b3, 0xb00336006ccce5b3, 0xb004d6006ccce5b3, 0x10304d6006ccce5b3, 0x32c16006ccce5b3, 0x4ac16006ccce5b3, 0x112c16006ccce5b3, 0x302c16006ccce5b3, 0x80ac16006ccce5b3, 0x902c16006ccce5b3, 0xb02c16006ccce5b3, 0x100ac16006ccce5b3, 0x1012c16006ccce5b3, 0x1032c16006ccce5b3, 0x3002c16006ccce5b3, 0x300ac16006ccce5b3, 0x3012c16006ccce5b3]
private def witnesses936 : ℕ × ℕ := (73, 0x38a2b910765400010690000048a2b910765300010688000048a2b9137650000106810000ba984653021700120680000078a2b910465300010618000078a2b9134650000106110000ba987653021400120610000078a2b9143650000106090000ba987654021300120608000074ba98652301000006060000ba9876543120001306040000ba9876543210001306020000ba9876543210001206010000ba987654321000110600000098ba3210765400030490000098ba4210765300030488000098ba42137650000304810000b9a846530217000e0480000098ba7210465300030418000098ba72134650000304110000b9a876530214000e0410000098ba72143650000304090000b9a876540213000e04080000b9a876543210001004060000b9a876543120000f04040000b9a876543210000f04020000b9a876543210000e04010000a8b932107654000302900000a8b942107653000302880000a8b942137650000302810000ba9846530217000e02800000a8b972104653000302180000a8b972134650000302110000ba9876530214000e02100000a8b972143650000302090000ba9876540213000e02080000ba9876543210001002060000ba9876543120000f02040000ba9876543210000f02020000ba9876543210000e02010000a9b836507214000201900000a9b846507213000201880000a9b846537210000201810000ba9846530217000b01800000ba9876543210000d01600000ba9875643210000c01400000ba9876543210000c01200000a9b876504213000201180000a9b876534210000201110000ba9876530214000b01100000a9b876543210000201090000ba9876540213000b01080000ba9876543210000b01010000ab9806574213000400980000ab9836574210000400910000ba9836507214000800900000ab9846573210000400890000ba9846507213000800880000ba9846537210000800810000ab8971243650000600640000ab8972143650000600620000ba9876543210000a00600000ab9875643210000500460000ba9875643120000900440000ba9875643210000900420000ab9876543210000500260000ba9876543120000900240000ba9876543210000900220000ab9876543210000400190000ba9876504213000800180000ba9876534210000800110000ba9876543210000800090000ba987654321000070006)
private theorem source936 : table11.word 936 = 0x2c16006ccce5b3 := by decide +kernel
private theorem verified936 : checkLocalExtensions 11 26 0x2c16006ccce5b3 targets936 witnesses936 = true := by
  decide +kernel
private theorem indices936 : checkTargetIndices table12 targets936 [88, 656, 3238, 3248, 3282, 3302, 3305, 3317, 3318, 3319, 3320, 3321, 3322, 3323, 3324, 3325, 3326, 3327, 3328, 3329] = true := by
  decide +kernel
private theorem accepts936 : LocalRowAccepted (table11.word 936) :=
  acceptLocalRow source936 verified936 indices936

private def targets937 : Array ℕ := #[]
private def witnesses937 : ℕ × ℕ := (0, 0x0)
private theorem source937 : table11.word 937 = 0x4040119ccce5b3 := by decide +kernel
private theorem verified937 : checkLocalExtensions 11 26 0x4040119ccce5b3 targets937 witnesses937 = true := by
  decide +kernel
private theorem indices937 : checkTargetIndices table12 targets937 [] = true := by
  decide +kernel
private theorem accepts937 : LocalRowAccepted (table11.word 937) :=
  acceptLocalRow source937 verified937 indices937

private def targets938 : Array ℕ := #[]
private def witnesses938 : ℕ × ℕ := (0, 0x0)
private theorem source938 : table11.word 938 = 0x4100119ccce5b3 := by decide +kernel
private theorem verified938 : checkLocalExtensions 11 26 0x4100119ccce5b3 targets938 witnesses938 = true := by
  decide +kernel
private theorem indices938 : checkTargetIndices table12 targets938 [] = true := by
  decide +kernel
private theorem accepts938 : LocalRowAccepted (table11.word 938) :=
  acceptLocalRow source938 verified938 indices938

private def targets939 : Array ℕ := #[]
private def witnesses939 : ℕ × ℕ := (0, 0x0)
private theorem source939 : table11.word 939 = 0x5000119ccce5b3 := by decide +kernel
private theorem verified939 : checkLocalExtensions 11 26 0x5000119ccce5b3 targets939 witnesses939 = true := by
  decide +kernel
private theorem indices939 : checkTargetIndices table12 targets939 [] = true := by
  decide +kernel
private theorem accepts939 : LocalRowAccepted (table11.word 939) :=
  acceptLocalRow source939 verified939 indices939

private def targets940 : Array ℕ := #[]
private def witnesses940 : ℕ × ℕ := (0, 0x0)
private theorem source940 : table11.word 940 = 0x6000119ccce5b3 := by decide +kernel
private theorem verified940 : checkLocalExtensions 11 26 0x6000119ccce5b3 targets940 witnesses940 = true := by
  decide +kernel
private theorem indices940 : checkTargetIndices table12 targets940 [] = true := by
  decide +kernel
private theorem accepts940 : LocalRowAccepted (table11.word 940) :=
  acceptLocalRow source940 verified940 indices940

private def targets941 : Array ℕ := #[]
private def witnesses941 : ℕ × ℕ := (0, 0x0)
private theorem source941 : table11.word 941 = 0x4080219ccce5b3 := by decide +kernel
private theorem verified941 : checkLocalExtensions 11 26 0x4080219ccce5b3 targets941 witnesses941 = true := by
  decide +kernel
private theorem indices941 : checkTargetIndices table12 targets941 [] = true := by
  decide +kernel
private theorem accepts941 : LocalRowAccepted (table11.word 941) :=
  acceptLocalRow source941 verified941 indices941

private def targets942 : Array ℕ := #[]
private def witnesses942 : ℕ × ℕ := (0, 0x0)
private theorem source942 : table11.word 942 = 0x5000219ccce5b3 := by decide +kernel
private theorem verified942 : checkLocalExtensions 11 26 0x5000219ccce5b3 targets942 witnesses942 = true := by
  decide +kernel
private theorem indices942 : checkTargetIndices table12 targets942 [] = true := by
  decide +kernel
private theorem accepts942 : LocalRowAccepted (table11.word 942) :=
  acceptLocalRow source942 verified942 indices942

private def targets943 : Array ℕ := #[]
private def witnesses943 : ℕ × ℕ := (0, 0x0)
private theorem source943 : table11.word 943 = 0x6000219ccce5b3 := by decide +kernel
private theorem verified943 : checkLocalExtensions 11 26 0x6000219ccce5b3 targets943 witnesses943 = true := by
  decide +kernel
private theorem indices943 : checkTargetIndices table12 targets943 [] = true := by
  decide +kernel
private theorem accepts943 : LocalRowAccepted (table11.word 943) :=
  acceptLocalRow source943 verified943 indices943

private def targets944 : Array ℕ := #[]
private def witnesses944 : ℕ × ℕ := (0, 0x0)
private theorem source944 : table11.word 944 = 0x20619ccce5b3 := by decide +kernel
private theorem verified944 : checkLocalExtensions 11 26 0x20619ccce5b3 targets944 witnesses944 = true := by
  decide +kernel
private theorem indices944 : checkTargetIndices table12 targets944 [] = true := by
  decide +kernel
private theorem accepts944 : LocalRowAccepted (table11.word 944) :=
  acceptLocalRow source944 verified944 indices944

private def targets945 : Array ℕ := #[]
private def witnesses945 : ℕ × ℕ := (0, 0x0)
private theorem source945 : table11.word 945 = 0x40619ccce5b3 := by decide +kernel
private theorem verified945 : checkLocalExtensions 11 26 0x40619ccce5b3 targets945 witnesses945 = true := by
  decide +kernel
private theorem indices945 : checkTargetIndices table12 targets945 [] = true := by
  decide +kernel
private theorem accepts945 : LocalRowAccepted (table11.word 945) :=
  acceptLocalRow source945 verified945 indices945

private def targets946 : Array ℕ := #[0xce020606ccce5b3, 0x4c6020606ccce5b3, 0xce400606ccce5b3, 0x38000c0619ccce5b3]
private def witnesses946 : ℕ × ℕ := (7, 0xba98765432100003070000008ba9465302170001068000008ba9756432100002064000008ba9765432100002062000008ba9765302140000061000008ba9765402130000060800008ba97654321000000601)
private theorem source946 : table11.word 946 = 0xc0619ccce5b3 := by decide +kernel
private theorem verified946 : checkLocalExtensions 11 26 0xc0619ccce5b3 targets946 witnesses946 = true := by
  decide +kernel
private theorem indices946 : checkTargetIndices table12 targets946 [3011, 3014, 3025, 3330] = true := by
  decide +kernel
private theorem accepts946 : LocalRowAccepted (table11.word 946) :=
  acceptLocalRow source946 verified946 indices946

private def targets947 : Array ℕ := #[0xce200906ccce5b3, 0x136200906ccce5b3, 0x44e200906ccce5b3, 0x3800120619ccce5b3]
private def witnesses947 : ℕ × ℕ := (5, 0xba98765432100003070000008ba9465732100002068000008b9a574623010001064000008b9a674523010001062000008ba97654321000000610)
private theorem source947 : table11.word 947 = 0x120619ccce5b3 := by decide +kernel
private theorem verified947 : checkLocalExtensions 11 26 0x120619ccce5b3 targets947 witnesses947 = true := by
  decide +kernel
private theorem indices947 : checkTargetIndices table12 targets947 [3036, 3037, 3039, 3331] = true := by
  decide +kernel
private theorem accepts947 : LocalRowAccepted (table11.word 947) :=
  acceptLocalRow source947 verified947 indices947

theorem localBlock78 (i : ℕ) (hi : 936 ≤ i ∧ i < 948) :
    LocalRowAccepted (table11.word i) := by
  by_cases h936 : i = 936
  · rw [h936]; exact accepts936
  by_cases h937 : i = 937
  · rw [h937]; exact accepts937
  by_cases h938 : i = 938
  · rw [h938]; exact accepts938
  by_cases h939 : i = 939
  · rw [h939]; exact accepts939
  by_cases h940 : i = 940
  · rw [h940]; exact accepts940
  by_cases h941 : i = 941
  · rw [h941]; exact accepts941
  by_cases h942 : i = 942
  · rw [h942]; exact accepts942
  by_cases h943 : i = 943
  · rw [h943]; exact accepts943
  by_cases h944 : i = 944
  · rw [h944]; exact accepts944
  by_cases h945 : i = 945
  · rw [h945]; exact accepts945
  by_cases h946 : i = 946
  · rw [h946]; exact accepts946
  rw [show i = 947 by omega]; exact accepts947
end Erdos23Residual25D12
