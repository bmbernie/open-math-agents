import Erdos23ResidualD12Local

namespace Erdos23Residual25D12
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 8192


private def targets900 : Array ℕ := #[]
private def witnesses900 : ℕ × ℕ := (0, 0x0)
private theorem source900 : table11.word 900 = 0x2030106ccce5b3 := by decide +kernel
private theorem verified900 : checkLocalExtensions 11 26 0x2030106ccce5b3 targets900 witnesses900 = true := by
  decide +kernel
private theorem indices900 : checkTargetIndices table12 targets900 [] = true := by
  decide +kernel
private theorem accepts900 : LocalRowAccepted (table11.word 900) :=
  acceptLocalRow source900 verified900 indices900

private def targets901 : Array ℕ := #[]
private def witnesses901 : ℕ × ℕ := (0, 0x0)
private theorem source901 : table11.word 901 = 0x2110106ccce5b3 := by decide +kernel
private theorem verified901 : checkLocalExtensions 11 26 0x2110106ccce5b3 targets901 witnesses901 = true := by
  decide +kernel
private theorem indices901 : checkTargetIndices table12 targets901 [] = true := by
  decide +kernel
private theorem accepts901 : LocalRowAccepted (table11.word 901) :=
  acceptLocalRow source901 verified901 indices901

private def targets902 : Array ℕ := #[]
private def witnesses902 : ℕ × ℕ := (0, 0x0)
private theorem source902 : table11.word 902 = 0x2410106ccce5b3 := by decide +kernel
private theorem verified902 : checkLocalExtensions 11 26 0x2410106ccce5b3 targets902 witnesses902 = true := by
  decide +kernel
private theorem indices902 : checkTargetIndices table12 targets902 [] = true := by
  decide +kernel
private theorem accepts902 : LocalRowAccepted (table11.word 902) :=
  acceptLocalRow source902 verified902 indices902

private def targets903 : Array ℕ := #[]
private def witnesses903 : ℕ × ℕ := (0, 0x0)
private theorem source903 : table11.word 903 = 0x4050106ccce5b3 := by decide +kernel
private theorem verified903 : checkLocalExtensions 11 26 0x4050106ccce5b3 targets903 witnesses903 = true := by
  decide +kernel
private theorem indices903 : checkTargetIndices table12 targets903 [] = true := by
  decide +kernel
private theorem accepts903 : LocalRowAccepted (table11.word 903) :=
  acceptLocalRow source903 verified903 indices903

private def targets904 : Array ℕ := #[]
private def witnesses904 : ℕ × ℕ := (0, 0x0)
private theorem source904 : table11.word 904 = 0x4110106ccce5b3 := by decide +kernel
private theorem verified904 : checkLocalExtensions 11 26 0x4110106ccce5b3 targets904 witnesses904 = true := by
  decide +kernel
private theorem indices904 : checkTargetIndices table12 targets904 [] = true := by
  decide +kernel
private theorem accepts904 : LocalRowAccepted (table11.word 904) :=
  acceptLocalRow source904 verified904 indices904

private def targets905 : Array ℕ := #[]
private def witnesses905 : ℕ × ℕ := (0, 0x0)
private theorem source905 : table11.word 905 = 0x4410106ccce5b3 := by decide +kernel
private theorem verified905 : checkLocalExtensions 11 26 0x4410106ccce5b3 targets905 witnesses905 = true := by
  decide +kernel
private theorem indices905 : checkTargetIndices table12 targets905 [] = true := by
  decide +kernel
private theorem accepts905 : LocalRowAccepted (table11.word 905) :=
  acceptLocalRow source905 verified905 indices905

private def targets906 : Array ℕ := #[]
private def witnesses906 : ℕ × ℕ := (0, 0x0)
private theorem source906 : table11.word 906 = 0x30906ccce5b3 := by decide +kernel
private theorem verified906 : checkLocalExtensions 11 26 0x30906ccce5b3 targets906 witnesses906 = true := by
  decide +kernel
private theorem indices906 : checkTargetIndices table12 targets906 [] = true := by
  decide +kernel
private theorem accepts906 : LocalRowAccepted (table11.word 906) :=
  acceptLocalRow source906 verified906 indices906

private def targets907 : Array ℕ := #[0x84e020606ccce5b3, 0x8c6020606ccce5b3, 0x84e400606ccce5b3, 0x84e200906ccce5b3, 0x1036200906ccce5b3, 0x20480d0906ccce5b3, 0x20880d0906ccce5b3, 0x23000d0906ccce5b3, 0x24800d0906ccce5b3]
private def witnesses907 : ℕ × ℕ := (17, 0x8b9a465732100004068000008ba9574623010003064000008ba9674523010003062000008b9a765432100004061000009ba8465302170001058000009ba8756432100002054000009ba8765432100002052000009ba8765302140001051000009ba8765402130000050800009ba876543210000005010000ba9876543210000804900000ba9846570213000604880000ba9846573210000604810000ba9876543210000704600000ba9876540213000604180000ba9876543210000604110000ba987654321000050409)
private theorem source907 : table11.word 907 = 0xd0906ccce5b3 := by decide +kernel
private theorem verified907 : checkLocalExtensions 11 26 0xd0906ccce5b3 targets907 witnesses907 = true := by
  decide +kernel
private theorem indices907 : checkTargetIndices table12 targets907 [3015, 3016, 3029, 3041, 3046, 3086, 3087, 3088, 3089] = true := by
  decide +kernel
private theorem accepts907 : LocalRowAccepted (table11.word 907) :=
  acceptLocalRow source907 verified907 indices907

private def targets908 : Array ℕ := #[]
private def witnesses908 : ℕ × ℕ := (0, 0x0)
private theorem source908 : table11.word 908 = 0x210906ccce5b3 := by decide +kernel
private theorem verified908 : checkLocalExtensions 11 26 0x210906ccce5b3 targets908 witnesses908 = true := by
  decide +kernel
private theorem indices908 : checkTargetIndices table12 targets908 [] = true := by
  decide +kernel
private theorem accepts908 : LocalRowAccepted (table11.word 908) :=
  acceptLocalRow source908 verified908 indices908

private def targets909 : Array ℕ := #[0x88e200906ccce5b3, 0xc0e200906ccce5b3, 0x1116200906ccce5b3, 0x84e022206ccce5b3, 0x8c6022206ccce5b3, 0x84e802206ccce5b3, 0x20880d0906ccce5b3, 0x2110230906ccce5b3, 0x2300230906ccce5b3, 0x2440230906ccce5b3]
private def witnesses909 : ℕ × ℕ := (16, 0x8ba9674523010005068000008ba9574213060004064000008ba9674213050004062000008ba9674513020003060400008ba9674523010003060200009ba8365742100001058000009b8a573624010002054000009b8a673524010002052000009ba876534210000005080000ba9876543210000904880000ba9876543210000804600000ba9875643120000704440000ba9875643210000704420000ba9876543120000704240000ba9876543210000704220000ab987654321000060406)
private theorem source909 : table11.word 909 = 0x230906ccce5b3 := by decide +kernel
private theorem verified909 : checkLocalExtensions 11 26 0x230906ccce5b3 targets909 witnesses909 = true := by
  decide +kernel
private theorem indices909 : checkTargetIndices table12 targets909 [3042, 3044, 3047, 3061, 3062, 3074, 3087, 3090, 3091, 3092] = true := by
  decide +kernel
private theorem accepts909 : LocalRowAccepted (table11.word 909) :=
  acceptLocalRow source909 verified909 indices909

private def targets910 : Array ℕ := #[0x30330906ccce5b3, 0x48330906ccce5b3, 0x88330906ccce5b3, 0xc8330906ccce5b3, 0x110330906ccce5b3, 0x130330906ccce5b3, 0x300330906ccce5b3, 0x310330906ccce5b3, 0x408330906ccce5b3, 0x448330906ccce5b3, 0x480330906ccce5b3, 0x488330906ccce5b3, 0x808330906ccce5b3, 0x848330906ccce5b3, 0x880330906ccce5b3, 0x888330906ccce5b3, 0x900330906ccce5b3, 0xb00330906ccce5b3, 0xc00330906ccce5b3, 0xc08330906ccce5b3, 0xc80330906ccce5b3, 0x1010330906ccce5b3, 0x1030330906ccce5b3, 0x1080330906ccce5b3, 0x1100330906ccce5b3, 0x1110330906ccce5b3, 0x1300330906ccce5b3, 0x1400330906ccce5b3, 0x1480330906ccce5b3, 0x2010330906ccce5b3, 0x2030330906ccce5b3, 0x2100330906ccce5b3, 0x2110330906ccce5b3, 0x2300330906ccce5b3, 0x2400330906ccce5b3, 0x2800330906ccce5b3, 0x2900330906ccce5b3, 0x2c00330906ccce5b3, 0x3000330906ccce5b3, 0x3010330906ccce5b3, 0x3100330906ccce5b3, 0x3400330906ccce5b3]
private def witnesses910 : ℕ × ℕ := (67, 0xba9876543210002906800000ba9875643210002806400000ba9876543210002806200000ba9876543120002706040000ba9876543210002706020000ba9876543210002606000000ba9876543210002505800000ba9875643210002405400000ba9876543210002405200000ba9876543210002305000000ba9876543210002204800000ba9876543210002104600000ba9875643120002004440000ba9875643210002004420000ba9875643210001f04400000ba9876543120002004240000ba9876543210002004220000ba9876543210001f04200000ba9876543210001e04060000ba9876543120001d04040000ba9876543210001d04020000ba9876543210001c02900000ba9876543210001b02800000ba9876543210001a02600000ba9875643120001902440000ba9875643210001902420000ba9875643210001802400000ba9876543120001902240000ba9876543210001902220000ba9876543210001802200000ba9876543210001702100000ba9876543210001602060000ba9876543120001502040000ba9876543210001502020000ba9876543210001401900000ba9876540213001301880000ba9876543210001301810000ba9876543210001201800000ba9876543210001101600000ba9875643210001001400000ba9876543210001001200000ba9876540213000f01180000ba9876543210000f01110000ba9876543210000e01100000ba9876543210000d01090000ba9876540213000c01080000ba9876543210000c01010000ba9876540213000b00980000ba9876543210000b00910000ba9876543210000a00900000ba9876543210000900890000ba9876540213000800880000ba9876543210000800810000ba9876543120000700640000ba9876543210000700620000ba9876543210000600600000ba9875643210000500460000ba9875643120000400440000ba9875643210000400420000ba9876543210000500260000ba9876543120000400240000ba9876543210000400220000ba9876543210000300190000ba9876540213000200180000ba9876543210000200110000ba9876543210000100090000ba987654321000000006)
private theorem source910 : table11.word 910 = 0x330906ccce5b3 := by decide +kernel
private theorem verified910 : checkLocalExtensions 11 26 0x330906ccce5b3 targets910 witnesses910 = true := by
  decide +kernel
private theorem indices910 : checkTargetIndices table12 targets910 [3093, 3094, 3095, 3096, 3097, 3098, 3099, 3100, 3101, 3102, 3103, 3104, 3105, 3106, 3107, 3108, 3109, 3110, 3111, 3112, 3113, 3114, 3115, 3116, 3117, 3118, 3119, 3120, 3121, 3122, 3123, 3124, 3125, 3126, 3127, 3128, 3129, 3130, 3131, 3132, 3133, 3134] = true := by
  decide +kernel
private theorem accepts910 : LocalRowAccepted (table11.word 910) :=
  acceptLocalRow source910 verified910 indices910

private def targets911 : Array ℕ := #[0xc86200906ccce5b3, 0x1306200906ccce5b3, 0x84e026006ccce5b3, 0x8c6026006ccce5b3, 0x23000d0906ccce5b3, 0x24800d0906ccce5b3, 0x2300230906ccce5b3, 0x2480c10906ccce5b3]
private def witnesses911 : ℕ × ℕ := (15, 0x8b9a421736500001068000008b9a721436500001061000008ba9174263050000060400008ba9274163050000060200009ba8465302170003058000009ba8765302140003051000009ba8765402130002050800009ba876543210000205010000ba9876543210000704900000ab9846570213000604880000ab9846573210000604810000ab9876540213000604180000ab9876543210000604110000ab8967452301000504090000ab987654321000040406)
private theorem source911 : table11.word 911 = 0xc10906ccce5b3 := by decide +kernel
private theorem verified911 : checkLocalExtensions 11 26 0xc10906ccce5b3 targets911 witnesses911 = true := by
  decide +kernel
private theorem indices911 : checkTargetIndices table12 targets911 [3045, 3048, 3081, 3082, 3088, 3089, 3091, 3135] = true := by
  decide +kernel
private theorem accepts911 : LocalRowAccepted (table11.word 911) :=
  acceptLocalRow source911 verified911 indices911

theorem localBlock75 (i : ℕ) (hi : 900 ≤ i ∧ i < 912) :
    LocalRowAccepted (table11.word i) := by
  by_cases h900 : i = 900
  · rw [h900]; exact accepts900
  by_cases h901 : i = 901
  · rw [h901]; exact accepts901
  by_cases h902 : i = 902
  · rw [h902]; exact accepts902
  by_cases h903 : i = 903
  · rw [h903]; exact accepts903
  by_cases h904 : i = 904
  · rw [h904]; exact accepts904
  by_cases h905 : i = 905
  · rw [h905]; exact accepts905
  by_cases h906 : i = 906
  · rw [h906]; exact accepts906
  by_cases h907 : i = 907
  · rw [h907]; exact accepts907
  by_cases h908 : i = 908
  · rw [h908]; exact accepts908
  by_cases h909 : i = 909
  · rw [h909]; exact accepts909
  by_cases h910 : i = 910
  · rw [h910]; exact accepts910
  rw [show i = 911 by omega]; exact accepts911
end Erdos23Residual25D12
