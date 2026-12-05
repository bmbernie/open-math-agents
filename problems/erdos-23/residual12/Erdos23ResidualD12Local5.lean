import Erdos23ResidualD12Local

namespace Erdos23Residual25D12
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 8192


private def targets48 : Array ℕ := #[0x3412c02919e0499b3]
private def witnesses48 : ℕ × ℕ := (1, 0xa794b568230100000560)
private theorem source48 : table11.word 48 = 0x5024619e0499b3 := by decide +kernel
private theorem verified48 : checkLocalExtensions 11 26 0x5024619e0499b3 targets48 witnesses48 = true := by
  decide +kernel
private theorem indices48 : checkTargetIndices table12 targets48 [13] = true := by
  decide +kernel
private theorem accepts48 : LocalRowAccepted (table11.word 48) :=
  acceptLocalRow source48 verified48 indices48

private def targets49 : Array ℕ := #[0x3901124619e0499b3, 0x39010c4619e0499b3]
private def witnesses49 : ℕ × ℕ := (2, 0xab9876543210000004890000ab987654321000010486)
private theorem source49 : table11.word 49 = 0x6404619e0499b3 := by decide +kernel
private theorem verified49 : checkLocalExtensions 11 26 0x6404619e0499b3 targets49 witnesses49 = true := by
  decide +kernel
private theorem indices49 : checkTargetIndices table12 targets49 [10, 20] = true := by
  decide +kernel
private theorem accepts49 : LocalRowAccepted (table11.word 49) :=
  acceptLocalRow source49 verified49 indices49

private def targets50 : Array ℕ := #[0x3c008c2919e0499b3, 0x3422842919e0499b3, 0x3c00e04619e0499b3]
private def witnesses50 : ℕ × ℕ := (4, 0xab98765432100002047000007650a9b824310001043800007653a9b82401000104310000a9b87654321000000429)
private theorem source50 : table11.word 50 = 0x7004619e0499b3 := by decide +kernel
private theorem verified50 : checkLocalExtensions 11 26 0x7004619e0499b3 targets50 witnesses50 = true := by
  decide +kernel
private theorem indices50 : checkTargetIndices table12 targets50 [7, 12, 19] = true := by
  decide +kernel
private theorem accepts50 : LocalRowAccepted (table11.word 50) :=
  acceptLocalRow source50 verified50 indices50

private def targets51 : Array ℕ := #[0x3c00e07019e0499b3]
private def witnesses51 : ℕ × ℕ := (1, 0xba987654321000000780)
private theorem source51 : table11.word 51 = 0xe07019e0499b3 := by decide +kernel
private theorem verified51 : checkLocalExtensions 11 26 0xe07019e0499b3 targets51 witnesses51 = true := by
  decide +kernel
private theorem indices51 : checkTargetIndices table12 targets51 [25] = true := by
  decide +kernel
private theorem accepts51 : LocalRowAccepted (table11.word 51) :=
  acceptLocalRow source51 verified51 indices51

private def targets52 : Array ℕ := #[]
private def witnesses52 : ℕ × ℕ := (0, 0x0)
private theorem source52 : table11.word 52 = 0x10c7019e0499b3 := by decide +kernel
private theorem verified52 : checkLocalExtensions 11 26 0x10c7019e0499b3 targets52 witnesses52 = true := by
  decide +kernel
private theorem indices52 : checkTargetIndices table12 targets52 [] = true := by
  decide +kernel
private theorem accepts52 : LocalRowAccepted (table11.word 52) :=
  acceptLocalRow source52 verified52 indices52

private def targets53 : Array ℕ := #[0x3412c02919e0499b3]
private def witnesses53 : ℕ × ℕ := (2, 0x571a964b3820000007040000572a964b381000000702)
private theorem source53 : table11.word 53 = 0x1127019e0499b3 := by decide +kernel
private theorem verified53 : checkLocalExtensions 11 26 0x1127019e0499b3 targets53 witnesses53 = true := by
  decide +kernel
private theorem indices53 : checkTargetIndices table12 targets53 [13] = true := by
  decide +kernel
private theorem accepts53 : LocalRowAccepted (table11.word 53) :=
  acceptLocalRow source53 verified53 indices53

private def targets54 : Array ℕ := #[0x340a0c7019e0499b3]
private def witnesses54 : ℕ × ℕ := (2, 0xba9876540213000006880000ba987654321000000681)
private theorem source54 : table11.word 54 = 0x20c7019e0499b3 := by decide +kernel
private theorem verified54 : checkLocalExtensions 11 26 0x20c7019e0499b3 targets54 witnesses54 = true := by
  decide +kernel
private theorem indices54 : checkTargetIndices table12 targets54 [26] = true := by
  decide +kernel
private theorem accepts54 : LocalRowAccepted (table11.word 54) :=
  acceptLocalRow source54 verified54 indices54

private def targets55 : Array ℕ := #[0x340a847019e0499b3, 0x3422847019e0499b3]
private def witnesses55 : ℕ × ℕ := (3, 0xba9876540213000006880000ba9876543210000106840000ba987654321000000681)
private theorem source55 : table11.word 55 = 0x2847019e0499b3 := by decide +kernel
private theorem verified55 : checkLocalExtensions 11 26 0x2847019e0499b3 targets55 witnesses55 = true := by
  decide +kernel
private theorem indices55 : checkTargetIndices table12 targets55 [27, 28] = true := by
  decide +kernel
private theorem accepts55 : LocalRowAccepted (table11.word 55) :=
  acceptLocalRow source55 verified55 indices55

private def targets56 : Array ℕ := #[0x3422847019e0499b3, 0x340ac07019e0499b3]
private def witnesses56 : ℕ × ℕ := (4, 0xba98765402130001068800008a3b061294570000068400008a3b06219457000006820000ba987654321000010681)
private theorem source56 : table11.word 56 = 0x2c07019e0499b3 := by decide +kernel
private theorem verified56 : checkLocalExtensions 11 26 0x2c07019e0499b3 targets56 witnesses56 = true := by
  decide +kernel
private theorem indices56 : checkTargetIndices table12 targets56 [28, 29] = true := by
  decide +kernel
private theorem accepts56 : LocalRowAccepted (table11.word 56) :=
  acceptLocalRow source56 verified56 indices56

private def targets57 : Array ℕ := #[0x3412c02919e0499b3]
private def witnesses57 : ℕ × ℕ := (1, 0x592b764a381000000609)
private theorem source57 : table11.word 57 = 0x3047019e0499b3 := by decide +kernel
private theorem verified57 : checkLocalExtensions 11 26 0x3047019e0499b3 targets57 witnesses57 = true := by
  decide +kernel
private theorem indices57 : checkTargetIndices table12 targets57 [13] = true := by
  decide +kernel
private theorem accepts57 : LocalRowAccepted (table11.word 57) :=
  acceptLocalRow source57 verified57 indices57

private def targets58 : Array ℕ := #[0x340a0c7019e0499b3, 0x340a847019e0499b3, 0x340ac07019e0499b3]
private def witnesses58 : ℕ × ℕ := (4, 0xab9876543210000205600000ab9876543120000105440000ab9876543210000105420000ab987654321000000506)
private theorem source58 : table11.word 58 = 0x5027019e0499b3 := by decide +kernel
private theorem verified58 : checkLocalExtensions 11 26 0x5027019e0499b3 targets58 witnesses58 = true := by
  decide +kernel
private theorem indices58 : checkTargetIndices table12 targets58 [26, 27, 29] = true := by
  decide +kernel
private theorem accepts58 : LocalRowAccepted (table11.word 58) :=
  acceptLocalRow source58 verified58 indices58

private def targets59 : Array ℕ := #[0x3422847019e0499b3]
private def witnesses59 : ℕ × ℕ := (2, 0x8b3a06219457000005600000ab987654312000000544)
private theorem source59 : table11.word 59 = 0x5047019e0499b3 := by decide +kernel
private theorem verified59 : checkLocalExtensions 11 26 0x5047019e0499b3 targets59 witnesses59 = true := by
  decide +kernel
private theorem indices59 : checkTargetIndices table12 targets59 [28] = true := by
  decide +kernel
private theorem accepts59 : LocalRowAccepted (table11.word 59) :=
  acceptLocalRow source59 verified59 indices59

theorem localBlock4 (i : ℕ) (hi : 48 ≤ i ∧ i < 60) :
    LocalRowAccepted (table11.word i) := by
  by_cases h48 : i = 48
  · rw [h48]; exact accepts48
  by_cases h49 : i = 49
  · rw [h49]; exact accepts49
  by_cases h50 : i = 50
  · rw [h50]; exact accepts50
  by_cases h51 : i = 51
  · rw [h51]; exact accepts51
  by_cases h52 : i = 52
  · rw [h52]; exact accepts52
  by_cases h53 : i = 53
  · rw [h53]; exact accepts53
  by_cases h54 : i = 54
  · rw [h54]; exact accepts54
  by_cases h55 : i = 55
  · rw [h55]; exact accepts55
  by_cases h56 : i = 56
  · rw [h56]; exact accepts56
  by_cases h57 : i = 57
  · rw [h57]; exact accepts57
  by_cases h58 : i = 58
  · rw [h58]; exact accepts58
  rw [show i = 59 by omega]; exact accepts59
end Erdos23Residual25D12
