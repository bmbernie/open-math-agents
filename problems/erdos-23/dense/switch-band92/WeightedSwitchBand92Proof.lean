import WeightedSwitchBand92Chart
import WeightedSwitchMinFiveFinal
import WeightedSwitch92Seed00
import WeightedSwitch92Seed01
import WeightedSwitch92Seed02
import WeightedSwitch92Seed03
import WeightedSwitch92Seed04
import WeightedSwitch92Seed05
import WeightedSwitch92Seed06
import WeightedSwitch92Seed07
import WeightedSwitch92Seed08
import WeightedSwitch92Seed09
import WeightedSwitch92Seed10
import WeightedSwitch92Seed11
import WeightedSwitch92Seed12
import WeightedSwitch92Seed13
import WeightedSwitch92Seed14
import WeightedSwitch92Seed15
import WeightedSwitch92Seed16

namespace Erdos23SwitchSat.Band92
open Finset SimpleGraph N5Reduction
open scoped Classical
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def selectedSeeds57 : List GraphSeed := [
  WeakH56Min00.seed,
  twoFourSeed,
  WeakH56Min12.seed,
  WeakH56Min02.seed,
  WeakH56Min09.seed,
  WeakH56Min07.seed,
  WeakH56Min11.seed,
  WeakH56Min01.seed,
  WeakH56Min15.seed,
  WeakH56Min16.seed,
  WeakH56Min04.seed,
  H56Seed05.seed,
  WeakH56Min13.seed,
  H56Seed42.seed,
  H56Seed45.seed,
  H56Seed40.seed,
  H56Seed54.seed,
  H56Seed39.seed,
  ExtraMinH56Seed00.seed,
  ExtraMinH56Seed01.seed,
  ExtraMinH56Seed02.seed,
  m92Weak9_000.seed,
  m92Weak9_001.seed,
  m92Weak9_002.seed,
  m92Weak9_003.seed,
  m92Weak9_004.seed,
  m92Weak9_005.seed,
  m92Weak9_009.seed,
  m92Weak9_010.seed,
  m92Weak9_011.seed,
  m92Weak9_014.seed
]

theorem selectedOk57 : (selectedSeeds57.all fun s =>
    decide (67-57 ≤ s.target) && (s.weights.all fun w => decide (1 ≤ w))) = true := by
  decide +kernel

def selectedSeeds58 : List GraphSeed := [
  WeakH56Min00.seed,
  WeakH57Min03.seed,
  twoFourSeed,
  WeakH57Min00.seed,
  WeakH56Min12.seed,
  oneThreeSeed,
  WeakH56Min02.seed,
  WeakH56Min09.seed,
  WeakH57Min13.seed,
  WeakH56Min07.seed,
  WeakH56Min11.seed,
  WeakH56Min01.seed,
  WeakH57Min06.seed,
  WeakH56Min15.seed,
  WeakH57Min05.seed,
  WeakH56Min16.seed,
  WeakH56Min04.seed,
  WeakH57Min04.seed,
  H56Seed05.seed,
  WeakH57Min07.seed,
  WeakH56Min13.seed,
  WeakH57Min08.seed,
  H57Seed13.seed,
  H56Seed42.seed,
  H56Seed45.seed,
  H56Seed40.seed,
  H56Seed54.seed,
  H56Seed39.seed,
  ExtraMinH56Seed00.seed,
  ExtraMinH56Seed01.seed,
  ExtraMinH56Seed02.seed,
  ExtraMinH57Seed03.seed,
  ExtraMinH57Seed04.seed,
  ExtraMinH57Seed05.seed,
  Min5ReducedH57Seed00.seed,
  Min5ReducedH57Seed01.seed,
  m92Weak9_000.seed,
  m92Weak9_001.seed,
  m92Weak9_002.seed,
  m92Weak9_003.seed,
  m92Weak9_004.seed,
  m92Weak9_005.seed,
  m92Weak8_006.seed,
  m92Weak9_009.seed,
  m92Weak9_010.seed,
  m92Weak9_011.seed,
  m92Weak8_012.seed,
  m92Weak8_013.seed,
  m92Weak9_014.seed
]

theorem selectedOk58 : (selectedSeeds58.all fun s =>
    decide (67-58 ≤ s.target) && (s.weights.all fun w => decide (1 ≤ w))) = true := by
  decide +kernel

def selectedSeeds59 : List GraphSeed := [
  WeakH56Min00.seed,
  WeakH57Min03.seed,
  twoFourSeed,
  WeakH57Min00.seed,
  ramseyEightSeed,
  WeakH58Min03.seed,
  WeakH56Min12.seed,
  WeakH58Min04.seed,
  oneThreeSeed,
  WeakH56Min02.seed,
  WeakH58Min01.seed,
  WeakH56Min09.seed,
  WeakH57Min13.seed,
  WeakH56Min07.seed,
  WeakH56Min11.seed,
  WeakH58Min06.seed,
  WeakH56Min01.seed,
  WeakH58Min02.seed,
  WeakH57Min06.seed,
  WeakH58Min00.seed,
  WeakH56Min15.seed,
  WeakH57Min05.seed,
  WeakH56Min16.seed,
  WeakH56Min04.seed,
  WeakH57Min04.seed,
  WeakH58Min05.seed,
  H56Seed05.seed,
  WeakH57Min07.seed,
  WeakH56Min13.seed,
  WeakH57Min08.seed,
  H57Seed13.seed,
  H56Seed42.seed,
  H56Seed45.seed,
  H56Seed40.seed,
  H56Seed54.seed,
  H56Seed39.seed,
  ExtraMinH56Seed00.seed,
  ExtraMinH56Seed01.seed,
  ExtraMinH56Seed02.seed,
  ExtraMinH57Seed03.seed,
  ExtraMinH57Seed04.seed,
  ExtraMinH57Seed05.seed,
  ExtraMinH58Seed06.seed,
  Min5ReducedH57Seed00.seed,
  Min5ReducedH57Seed01.seed,
  Min5ReducedH58Seed02.seed,
  Min5ReducedH58Seed03.seed,
  Min5ReducedH58Seed04.seed,
  m92Weak9_000.seed,
  m92Weak9_001.seed,
  m92Weak9_002.seed,
  m92Weak9_003.seed,
  m92Weak9_004.seed,
  m92Weak9_005.seed,
  m92Weak8_006.seed,
  m92Weak7_007.seed,
  m92Weak9_009.seed,
  m92Weak9_010.seed,
  m92Weak9_011.seed,
  m92Weak8_012.seed,
  m92Weak8_013.seed,
  m92Weak9_014.seed
]

theorem selectedOk59 : (selectedSeeds59.all fun s =>
    decide (67-59 ≤ s.target) && (s.weights.all fun w => decide (1 ≤ w))) = true := by
  decide +kernel

def selectedSeeds60 : List GraphSeed := [
  WeakH56Min00.seed,
  WeakH57Min03.seed,
  twoFourSeed,
  WeakH57Min00.seed,
  ramseyEightSeed,
  WeakH58Min03.seed,
  WeakH56Min12.seed,
  WeakH59Min00.seed,
  WeakH58Min04.seed,
  oneThreeSeed,
  WeakH56Min02.seed,
  WeakH58Min01.seed,
  WeakH56Min09.seed,
  WeakH57Min13.seed,
  WeakH56Min07.seed,
  WeakH56Min11.seed,
  WeakH58Min06.seed,
  WeakH56Min01.seed,
  WeakH58Min02.seed,
  WeakH57Min06.seed,
  WeakH58Min00.seed,
  WeakH56Min15.seed,
  WeakH59Min01.seed,
  ramseySevenSeed,
  WeakH57Min05.seed,
  WeakH56Min16.seed,
  WeakH56Min04.seed,
  WeakH57Min04.seed,
  WeakH58Min05.seed,
  H56Seed05.seed,
  WeakH57Min07.seed,
  WeakH56Min13.seed,
  WeakH59Min04.seed,
  WeakH57Min08.seed,
  H57Seed13.seed,
  H56Seed42.seed,
  H56Seed45.seed,
  H56Seed40.seed,
  H56Seed54.seed,
  H56Seed39.seed,
  ExtraMinH56Seed00.seed,
  ExtraMinH56Seed01.seed,
  ExtraMinH56Seed02.seed,
  ExtraMinH57Seed03.seed,
  ExtraMinH57Seed04.seed,
  ExtraMinH57Seed05.seed,
  ExtraMinH58Seed06.seed,
  ExtraMinH59Seed07.seed,
  Min5ReducedH57Seed00.seed,
  Min5ReducedH57Seed01.seed,
  Min5ReducedH58Seed02.seed,
  Min5ReducedH58Seed03.seed,
  Min5ReducedH58Seed04.seed,
  Min5ReducedH59Seed05.seed,
  Min5ReducedH59Seed06.seed,
  m92Weak9_000.seed,
  m92Weak9_001.seed,
  m92Weak9_002.seed,
  m92Weak9_003.seed,
  m92Weak9_004.seed,
  m92Weak9_005.seed,
  m92Weak8_006.seed,
  m92Weak7_007.seed,
  m92Weak6_008.seed,
  m92Weak9_009.seed,
  m92Weak9_010.seed,
  m92Weak9_011.seed,
  m92Weak8_012.seed,
  m92Weak8_013.seed,
  m92Weak9_014.seed,
  m92Weak6_015.seed,
  m92Weak6_016.seed
]

theorem selectedOk60 : (selectedSeeds60.all fun s =>
    decide (67-60 ≤ s.target) && (s.weights.all fun w => decide (1 ≤ w))) = true := by
  decide +kernel

def selectedSeeds61 : List GraphSeed := [
  WeakH56Min00.seed,
  WeakH57Min03.seed,
  twoFourSeed,
  WeakH57Min00.seed,
  ramseyEightSeed,
  WeakH58Min03.seed,
  WeakH56Min12.seed,
  WeakH59Min00.seed,
  WeakH58Min04.seed,
  oneThreeSeed,
  WeakH56Min02.seed,
  WeakH58Min01.seed,
  WeakH56Min09.seed,
  WeakH57Min13.seed,
  WeakH56Min07.seed,
  WeakH56Min11.seed,
  WeakH58Min06.seed,
  WeakH56Min01.seed,
  WeakH58Min02.seed,
  WeakH57Min06.seed,
  WeakH58Min00.seed,
  WeakH56Min15.seed,
  WeakH59Min01.seed,
  ramseySevenSeed,
  WeakH57Min05.seed,
  WeakH56Min16.seed,
  WeakH56Min04.seed,
  WeakH57Min04.seed,
  WeakH58Min05.seed,
  H56Seed05.seed,
  WeakH57Min07.seed,
  WeakH56Min13.seed,
  WeakH59Min04.seed,
  WeakH57Min08.seed,
  H57Seed13.seed,
  H56Seed42.seed,
  H56Seed45.seed,
  H56Seed40.seed,
  H56Seed54.seed,
  H56Seed39.seed,
  ExtraMinH56Seed00.seed,
  ExtraMinH56Seed01.seed,
  ExtraMinH56Seed02.seed,
  ExtraMinH57Seed03.seed,
  ExtraMinH57Seed04.seed,
  ExtraMinH57Seed05.seed,
  ExtraMinH58Seed06.seed,
  ExtraMinH59Seed07.seed,
  Min5ReducedH57Seed00.seed,
  Min5ReducedH57Seed01.seed,
  Min5ReducedH58Seed02.seed,
  Min5ReducedH58Seed03.seed,
  Min5ReducedH58Seed04.seed,
  Min5ReducedH59Seed05.seed,
  Min5ReducedH59Seed06.seed,
  Min5ReducedH60Seed07.seed,
  Min5ReducedH60Seed08.seed,
  Min5ReducedH60Seed09.seed,
  m92Weak9_000.seed,
  m92Weak9_001.seed,
  m92Weak9_002.seed,
  m92Weak9_003.seed,
  m92Weak9_004.seed,
  m92Weak9_005.seed,
  m92Weak8_006.seed,
  m92Weak7_007.seed,
  m92Weak6_008.seed,
  m92Weak9_009.seed,
  m92Weak9_010.seed,
  m92Weak9_011.seed,
  m92Weak8_012.seed,
  m92Weak8_013.seed,
  m92Weak9_014.seed,
  m92Weak6_015.seed,
  m92Weak6_016.seed,
  oneSwitchSeed 6 (by decide)
]

theorem selectedOk61 : (selectedSeeds61.all fun s =>
    decide (67-61 ≤ s.target) && (s.weights.all fun w => decide (1 ≤ w))) = true := by
  decide +kernel

def selectedSeeds62 : List GraphSeed := [
  WeakH56Min00.seed,
  WeakH57Min03.seed,
  twoFourSeed,
  WeakH57Min00.seed,
  ramseyEightSeed,
  WeakH58Min03.seed,
  WeakH56Min12.seed,
  WeakH59Min00.seed,
  WeakH58Min04.seed,
  oneThreeSeed,
  WeakH56Min02.seed,
  WeakH58Min01.seed,
  WeakH56Min09.seed,
  WeakH57Min13.seed,
  WeakH56Min07.seed,
  WeakH56Min11.seed,
  WeakH58Min06.seed,
  WeakH56Min01.seed,
  WeakH58Min02.seed,
  WeakH57Min06.seed,
  WeakH58Min00.seed,
  WeakH56Min15.seed,
  WeakH59Min01.seed,
  ramseySevenSeed,
  WeakH57Min05.seed,
  WeakH56Min16.seed,
  WeakH56Min04.seed,
  WeakH57Min04.seed,
  WeakH58Min05.seed,
  H56Seed05.seed,
  WeakH57Min07.seed,
  WeakH56Min13.seed,
  WeakH59Min04.seed,
  WeakH57Min08.seed,
  H57Seed13.seed,
  H56Seed42.seed,
  H56Seed45.seed,
  H56Seed40.seed,
  H56Seed54.seed,
  H56Seed39.seed,
  ExtraMinH56Seed00.seed,
  ExtraMinH56Seed01.seed,
  ExtraMinH56Seed02.seed,
  ExtraMinH57Seed03.seed,
  ExtraMinH57Seed04.seed,
  ExtraMinH57Seed05.seed,
  ExtraMinH58Seed06.seed,
  ExtraMinH59Seed07.seed,
  Min5ReducedH57Seed00.seed,
  Min5ReducedH57Seed01.seed,
  Min5ReducedH58Seed02.seed,
  Min5ReducedH58Seed03.seed,
  Min5ReducedH58Seed04.seed,
  Min5ReducedH59Seed05.seed,
  Min5ReducedH59Seed06.seed,
  Min5ReducedH60Seed07.seed,
  Min5ReducedH60Seed08.seed,
  Min5ReducedH60Seed09.seed,
  Min5ReducedH61Seed10.seed,
  Min5ReducedH61Seed11.seed,
  m92Weak9_000.seed,
  m92Weak9_001.seed,
  m92Weak9_002.seed,
  m92Weak9_003.seed,
  m92Weak9_004.seed,
  m92Weak9_005.seed,
  m92Weak8_006.seed,
  m92Weak7_007.seed,
  m92Weak6_008.seed,
  m92Weak9_009.seed,
  m92Weak9_010.seed,
  m92Weak9_011.seed,
  m92Weak8_012.seed,
  m92Weak8_013.seed,
  m92Weak9_014.seed,
  m92Weak6_015.seed,
  m92Weak6_016.seed,
  oneSwitchSeed 5 (by decide),
  oneSwitchSeed 6 (by decide)
]

theorem selectedOk62 : (selectedSeeds62.all fun s =>
    decide (67-62 ≤ s.target) && (s.weights.all fun w => decide (1 ≤ w))) = true := by
  decide +kernel

def selectedSeeds63 : List GraphSeed := [
  WeakH56Min00.seed,
  WeakH57Min03.seed,
  twoFourSeed,
  WeakH57Min00.seed,
  ramseyEightSeed,
  WeakH58Min03.seed,
  WeakH56Min12.seed,
  WeakH59Min00.seed,
  WeakH58Min04.seed,
  oneThreeSeed,
  WeakH56Min02.seed,
  WeakH58Min01.seed,
  WeakH56Min09.seed,
  WeakH57Min13.seed,
  WeakH56Min07.seed,
  WeakH56Min11.seed,
  WeakH58Min06.seed,
  WeakH56Min01.seed,
  WeakH58Min02.seed,
  WeakH57Min06.seed,
  WeakH58Min00.seed,
  WeakH56Min15.seed,
  WeakH59Min01.seed,
  ramseySevenSeed,
  WeakH57Min05.seed,
  WeakH56Min16.seed,
  WeakH56Min04.seed,
  WeakH57Min04.seed,
  WeakH58Min05.seed,
  H56Seed05.seed,
  WeakH57Min07.seed,
  WeakH56Min13.seed,
  WeakH59Min04.seed,
  WeakH57Min08.seed,
  H57Seed13.seed,
  H56Seed42.seed,
  H56Seed45.seed,
  H56Seed40.seed,
  H56Seed54.seed,
  H56Seed39.seed,
  ExtraMinH56Seed00.seed,
  ExtraMinH56Seed01.seed,
  ExtraMinH56Seed02.seed,
  ExtraMinH57Seed03.seed,
  ExtraMinH57Seed04.seed,
  ExtraMinH57Seed05.seed,
  ExtraMinH58Seed06.seed,
  ExtraMinH59Seed07.seed,
  Min5ReducedH57Seed00.seed,
  Min5ReducedH57Seed01.seed,
  Min5ReducedH58Seed02.seed,
  Min5ReducedH58Seed03.seed,
  Min5ReducedH58Seed04.seed,
  Min5ReducedH59Seed05.seed,
  Min5ReducedH59Seed06.seed,
  Min5ReducedH60Seed07.seed,
  Min5ReducedH60Seed08.seed,
  Min5ReducedH60Seed09.seed,
  Min5ReducedH61Seed10.seed,
  Min5ReducedH61Seed11.seed,
  Min5ReducedH62Seed12.seed,
  m92Weak9_000.seed,
  m92Weak9_001.seed,
  m92Weak9_002.seed,
  m92Weak9_003.seed,
  m92Weak9_004.seed,
  m92Weak9_005.seed,
  m92Weak8_006.seed,
  m92Weak7_007.seed,
  m92Weak6_008.seed,
  m92Weak9_009.seed,
  m92Weak9_010.seed,
  m92Weak9_011.seed,
  m92Weak8_012.seed,
  m92Weak8_013.seed,
  m92Weak9_014.seed,
  m92Weak6_015.seed,
  m92Weak6_016.seed,
  oneSwitchSeed 4 (by decide),
  oneSwitchSeed 5 (by decide),
  oneSwitchSeed 6 (by decide)
]

theorem selectedOk63 : (selectedSeeds63.all fun s =>
    decide (67-63 ≤ s.target) && (s.weights.all fun w => decide (1 ≤ w))) = true := by
  decide +kernel

def selectedSeeds64 : List GraphSeed := [
  WeakH56Min00.seed,
  WeakH57Min03.seed,
  twoFourSeed,
  WeakH57Min00.seed,
  ramseyEightSeed,
  WeakH58Min03.seed,
  WeakH56Min12.seed,
  WeakH59Min00.seed,
  WeakH58Min04.seed,
  oneThreeSeed,
  WeakH56Min02.seed,
  WeakH58Min01.seed,
  WeakH56Min09.seed,
  WeakH57Min13.seed,
  WeakH56Min07.seed,
  WeakH56Min11.seed,
  WeakH58Min06.seed,
  WeakH56Min01.seed,
  WeakH58Min02.seed,
  WeakH57Min06.seed,
  WeakH58Min00.seed,
  WeakH56Min15.seed,
  WeakH59Min01.seed,
  ramseySevenSeed,
  WeakH57Min05.seed,
  WeakH56Min16.seed,
  WeakH56Min04.seed,
  WeakH57Min04.seed,
  WeakH58Min05.seed,
  H56Seed05.seed,
  WeakH57Min07.seed,
  WeakH56Min13.seed,
  WeakH59Min04.seed,
  WeakH57Min08.seed,
  H57Seed13.seed,
  H56Seed42.seed,
  H56Seed45.seed,
  H56Seed40.seed,
  H56Seed54.seed,
  H56Seed39.seed,
  ExtraMinH56Seed00.seed,
  ExtraMinH56Seed01.seed,
  ExtraMinH56Seed02.seed,
  ExtraMinH57Seed03.seed,
  ExtraMinH57Seed04.seed,
  ExtraMinH57Seed05.seed,
  ExtraMinH58Seed06.seed,
  ExtraMinH59Seed07.seed,
  Min5ReducedH57Seed00.seed,
  Min5ReducedH57Seed01.seed,
  Min5ReducedH58Seed02.seed,
  Min5ReducedH58Seed03.seed,
  Min5ReducedH58Seed04.seed,
  Min5ReducedH59Seed05.seed,
  Min5ReducedH59Seed06.seed,
  Min5ReducedH60Seed07.seed,
  Min5ReducedH60Seed08.seed,
  Min5ReducedH60Seed09.seed,
  Min5ReducedH61Seed10.seed,
  Min5ReducedH61Seed11.seed,
  Min5ReducedH62Seed12.seed,
  m92Weak9_000.seed,
  m92Weak9_001.seed,
  m92Weak9_002.seed,
  m92Weak9_003.seed,
  m92Weak9_004.seed,
  m92Weak9_005.seed,
  m92Weak8_006.seed,
  m92Weak7_007.seed,
  m92Weak6_008.seed,
  m92Weak9_009.seed,
  m92Weak9_010.seed,
  m92Weak9_011.seed,
  m92Weak8_012.seed,
  m92Weak8_013.seed,
  m92Weak9_014.seed,
  m92Weak6_015.seed,
  m92Weak6_016.seed,
  oneSwitchSeed 3 (by decide),
  oneSwitchSeed 4 (by decide),
  oneSwitchSeed 5 (by decide),
  oneSwitchSeed 6 (by decide)
]

theorem selectedOk64 : (selectedSeeds64.all fun s =>
    decide (67-64 ≤ s.target) && (s.weights.all fun w => decide (1 ≤ w))) = true := by
  decide +kernel

def chosenSeeds : ℕ → List GraphSeed
  | 57 => selectedSeeds57
  | 58 => selectedSeeds58
  | 59 => selectedSeeds59
  | 60 => selectedSeeds60
  | 61 => selectedSeeds61
  | 62 => selectedSeeds62
  | 63 => selectedSeeds63
  | 64 => selectedSeeds64
  | _ => []

theorem chosenWeights (h : ℕ) : (chosenSeeds h).map GraphSeed.weights = weightsFor h := by
  by_cases low : h < 57
  · interval_cases h <;> rfl
  by_cases upper : h ≤ 64
  · interval_cases h <;> first | rfl | solve_by_elim [selectedOk57, selectedOk58, selectedOk59, selectedOk60, selectedOk61, selectedOk62, selectedOk63, selectedOk64]
  · obtain ⟨k,rfl⟩ : ∃ k : Nat, h=k+65 := ⟨h-65,by omega⟩
    rfl

theorem chosenOk (h : ℕ) : (chosenSeeds h).all (fun s =>
    decide (67-h ≤ s.target) && (s.weights.all fun w => decide (1 ≤ w))) = true := by
  by_cases low : h < 57
  · interval_cases h <;> rfl
  by_cases upper : h ≤ 64
  · interval_cases h <;> first | rfl | solve_by_elim [selectedOk57, selectedOk58, selectedOk59, selectedOk60, selectedOk61, selectedOk62, selectedOk63, selectedOk64]
  · obtain ⟨k,rfl⟩ : ∃ k : Nat, h=k+65 := ⟨h-65,by omega⟩
    rfl

def seedInputs : SeedInputs where
  seeds := chosenSeeds
  weights := chosenWeights
  enough h seed mem := of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (chosenOk h) seed mem)).1
  positive h seed mem w hw := of_decide_eq_true
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (chosenOk h) seed mem)).2 w hw)

theorem maximum_eight_impossible_92 (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (edges : G.edgeFinset.card = 92) (bad : ∀ c, 52 ≤ loss G c univ)
    (minimum : ∀ a, 6 ≤ G.degree a) (maximum : ∀ a, G.degree a ≤ 8)
    (saturated : ∀ a b, a ≠ b → ¬ G.Adj a b → ∃ y, G.Adj a y ∧ G.Adj b y) : False :=
  maximum_eight_impossible_92_of_seeds seedInputs G tf edges bad minimum maximum saturated

#print axioms maximum_eight_impossible_92
end Erdos23SwitchSat.Band92
