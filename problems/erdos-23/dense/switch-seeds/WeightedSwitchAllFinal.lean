import Erdos23HighSix91
import WeightedSwitchAnalytic
import WeightedSwitchSeeds00
import WeightedSwitchSeeds01
import WeightedSwitchSeeds02
import WeightedSwitchSeeds03
import WeightedSwitchSeeds04
import WeightedSwitchSeeds05
import WeightedSwitchSeeds06
import WeightedSwitchSeeds07
import WeightedSwitchSeeds08
import WeightedSwitchSeeds09
import WeightedSwitchSeeds10
import WeightedSwitchSeeds11
import WeightedSwitchSeeds12
import WeightedSwitchSeeds13
import WeightedSwitchExtraSeeds00
import WeightedSwitchExtraSeeds01
import WeightedSwitchExtraSeeds02
import WeightedSwitchExtraSeeds03
import WeightedSwitchExtraSeeds04
import WeightedSwitchExtraSeeds05
import WeightedSwitchExtraSeeds06
import WeightedSwitchExtraSeeds07
import WeightedSwitchAllDuals0
import WeightedSwitchAllDuals1
import WeightedSwitchAllDuals2
namespace Erdos23SwitchSat
open Finset SimpleGraph N5Reduction WeightedSwitchAll
open scoped Classical
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def allGraphSeeds56 : List GraphSeed := [WeakH56Min00.seed,twoFourSeed,WeakH56Min12.seed,WeakH56Min02.seed,WeakH56Min09.seed,WeakH56Min07.seed,WeakH56Min11.seed,WeakH56Min01.seed,WeakH56Min15.seed,WeakH56Min16.seed,WeakH56Min04.seed,H56Seed05.seed,WeakH56Min13.seed,H56Seed42.seed,H56Seed45.seed,H56Seed40.seed,H56Seed54.seed,H56Seed39.seed,ExtraMinH56Seed00.seed,ExtraMinH56Seed01.seed,ExtraMinH56Seed02.seed]
theorem allWeights56 : allGraphSeeds56.map GraphSeed.weights = seeds56 := rfl
theorem allEnough56 : allGraphSeeds56.all (fun seed => decide (66-56 ≤ seed.target)) = true := by decide +kernel
theorem allPositive56 : allGraphSeeds56.all (fun seed => seed.weights.all (fun w => decide (1 ≤ w))) = true := by decide +kernel
def allGraphSeeds57 : List GraphSeed := [WeakH56Min00.seed,WeakH57Min03.seed,twoFourSeed,WeakH57Min00.seed,WeakH56Min12.seed,oneThreeSeed,WeakH56Min02.seed,WeakH56Min09.seed,WeakH57Min13.seed,WeakH56Min07.seed,WeakH56Min11.seed,WeakH56Min01.seed,WeakH57Min06.seed,WeakH56Min15.seed,WeakH57Min05.seed,WeakH56Min16.seed,WeakH56Min04.seed,WeakH57Min04.seed,H56Seed05.seed,WeakH57Min07.seed,WeakH56Min13.seed,WeakH57Min08.seed,H57Seed13.seed,H56Seed42.seed,H56Seed45.seed,H56Seed40.seed,H56Seed54.seed,H56Seed39.seed,ExtraMinH56Seed00.seed,ExtraMinH56Seed01.seed,ExtraMinH56Seed02.seed,ExtraMinH57Seed03.seed,ExtraMinH57Seed04.seed,ExtraMinH57Seed05.seed]
theorem allWeights57 : allGraphSeeds57.map GraphSeed.weights = seeds57 := rfl
theorem allEnough57 : allGraphSeeds57.all (fun seed => decide (66-57 ≤ seed.target)) = true := by decide +kernel
theorem allPositive57 : allGraphSeeds57.all (fun seed => seed.weights.all (fun w => decide (1 ≤ w))) = true := by decide +kernel
def allGraphSeeds58 : List GraphSeed := [WeakH56Min00.seed,WeakH57Min03.seed,twoFourSeed,WeakH57Min00.seed,ramseyEightSeed,WeakH58Min03.seed,WeakH56Min12.seed,WeakH58Min04.seed,oneThreeSeed,WeakH56Min02.seed,WeakH58Min01.seed,WeakH56Min09.seed,WeakH57Min13.seed,WeakH56Min07.seed,WeakH56Min11.seed,WeakH58Min06.seed,WeakH56Min01.seed,WeakH58Min02.seed,WeakH57Min06.seed,WeakH58Min00.seed,WeakH56Min15.seed,WeakH57Min05.seed,WeakH56Min16.seed,WeakH56Min04.seed,WeakH57Min04.seed,WeakH58Min05.seed,H56Seed05.seed,WeakH57Min07.seed,WeakH56Min13.seed,WeakH57Min08.seed,H57Seed13.seed,H56Seed42.seed,H56Seed45.seed,H56Seed40.seed,H56Seed54.seed,H56Seed39.seed,ExtraMinH56Seed00.seed,ExtraMinH56Seed01.seed,ExtraMinH56Seed02.seed,ExtraMinH57Seed03.seed,ExtraMinH57Seed04.seed,ExtraMinH57Seed05.seed,ExtraMinH58Seed06.seed]
theorem allWeights58 : allGraphSeeds58.map GraphSeed.weights = seeds58 := rfl
theorem allEnough58 : allGraphSeeds58.all (fun seed => decide (66-58 ≤ seed.target)) = true := by decide +kernel
theorem allPositive58 : allGraphSeeds58.all (fun seed => seed.weights.all (fun w => decide (1 ≤ w))) = true := by decide +kernel
def allGraphSeeds59 : List GraphSeed := [WeakH56Min00.seed,WeakH57Min03.seed,twoFourSeed,WeakH57Min00.seed,ramseyEightSeed,WeakH58Min03.seed,WeakH56Min12.seed,WeakH59Min00.seed,WeakH58Min04.seed,oneThreeSeed,WeakH56Min02.seed,WeakH58Min01.seed,WeakH56Min09.seed,WeakH57Min13.seed,WeakH56Min07.seed,WeakH56Min11.seed,WeakH58Min06.seed,WeakH56Min01.seed,WeakH58Min02.seed,WeakH57Min06.seed,WeakH58Min00.seed,WeakH56Min15.seed,WeakH59Min01.seed,ramseySevenSeed,WeakH57Min05.seed,WeakH56Min16.seed,WeakH56Min04.seed,WeakH57Min04.seed,WeakH58Min05.seed,H56Seed05.seed,WeakH57Min07.seed,WeakH56Min13.seed,WeakH59Min04.seed,WeakH57Min08.seed,H57Seed13.seed,H56Seed42.seed,H56Seed45.seed,H56Seed40.seed,H56Seed54.seed,H56Seed39.seed,ExtraMinH56Seed00.seed,ExtraMinH56Seed01.seed,ExtraMinH56Seed02.seed,ExtraMinH57Seed03.seed,ExtraMinH57Seed04.seed,ExtraMinH57Seed05.seed,ExtraMinH58Seed06.seed,ExtraMinH59Seed07.seed]
theorem allWeights59 : allGraphSeeds59.map GraphSeed.weights = seeds59 := rfl
theorem allEnough59 : allGraphSeeds59.all (fun seed => decide (66-59 ≤ seed.target)) = true := by decide +kernel
theorem allPositive59 : allGraphSeeds59.all (fun seed => seed.weights.all (fun w => decide (1 ≤ w))) = true := by decide +kernel
def allMode0 : CheckedMode (⟨56,⟨0,10,6⟩⟩ : SwitchMode) where
  seeds := allGraphSeeds56
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough56 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive56 seed hs) w hw)
  boxes := items0
  cover := by rw [allWeights56,itemBoxes0]; exact covers56
  checked := checkedItems0
def allMode1 : CheckedMode (⟨56,⟨1,8,7⟩⟩ : SwitchMode) where
  seeds := allGraphSeeds56
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough56 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive56 seed hs) w hw)
  boxes := items1
  cover := by rw [allWeights56,itemBoxes1]; exact covers56
  checked := checkedItems1
def allMode2 : CheckedMode (⟨56,⟨2,6,8⟩⟩ : SwitchMode) where
  seeds := allGraphSeeds56
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough56 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive56 seed hs) w hw)
  boxes := items2
  cover := by rw [allWeights56,itemBoxes2]; exact covers56
  checked := checkedItems2
def allMode3 : CheckedMode (⟨56,⟨3,4,9⟩⟩ : SwitchMode) where
  seeds := allGraphSeeds56
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough56 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive56 seed hs) w hw)
  boxes := items3
  cover := by rw [allWeights56,itemBoxes3]; exact covers56
  checked := checkedItems3
def allMode4 : CheckedMode (⟨56,⟨4,2,10⟩⟩ : SwitchMode) where
  seeds := allGraphSeeds56
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough56 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive56 seed hs) w hw)
  boxes := items4
  cover := by rw [allWeights56,itemBoxes4]; exact covers56
  checked := checkedItems4
def allMode5 : CheckedMode (⟨57,⟨0,11,5⟩⟩ : SwitchMode) where
  seeds := allGraphSeeds57
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough57 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive57 seed hs) w hw)
  boxes := items5
  cover := by rw [allWeights57,itemBoxes5]; exact covers57
  checked := checkedItems5
def allMode6 : CheckedMode (⟨57,⟨1,9,6⟩⟩ : SwitchMode) where
  seeds := allGraphSeeds57
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough57 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive57 seed hs) w hw)
  boxes := items6
  cover := by rw [allWeights57,itemBoxes6]; exact covers57
  checked := checkedItems6
def allMode7 : CheckedMode (⟨57,⟨2,7,7⟩⟩ : SwitchMode) where
  seeds := allGraphSeeds57
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough57 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive57 seed hs) w hw)
  boxes := items7
  cover := by rw [allWeights57,itemBoxes7]; exact covers57
  checked := checkedItems7
def allMode8 : CheckedMode (⟨57,⟨3,5,8⟩⟩ : SwitchMode) where
  seeds := allGraphSeeds57
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough57 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive57 seed hs) w hw)
  boxes := items8
  cover := by rw [allWeights57,itemBoxes8]; exact covers57
  checked := checkedItems8
def allMode9 : CheckedMode (⟨57,⟨4,3,9⟩⟩ : SwitchMode) where
  seeds := allGraphSeeds57
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough57 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive57 seed hs) w hw)
  boxes := items9
  cover := by rw [allWeights57,itemBoxes9]; exact covers57
  checked := checkedItems9
def allMode10 : CheckedMode (⟨57,⟨5,1,10⟩⟩ : SwitchMode) where
  seeds := allGraphSeeds57
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough57 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive57 seed hs) w hw)
  boxes := items10
  cover := by rw [allWeights57,itemBoxes10]; exact covers57
  checked := checkedItems10
def allMode11 : CheckedMode (⟨58,⟨0,12,4⟩⟩ : SwitchMode) where
  seeds := allGraphSeeds58
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough58 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive58 seed hs) w hw)
  boxes := items11
  cover := by rw [allWeights58,itemBoxes11]; exact covers58
  checked := checkedItems11
def allMode12 : CheckedMode (⟨58,⟨1,10,5⟩⟩ : SwitchMode) where
  seeds := allGraphSeeds58
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough58 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive58 seed hs) w hw)
  boxes := items12
  cover := by rw [allWeights58,itemBoxes12]; exact covers58
  checked := checkedItems12
def allMode13 : CheckedMode (⟨58,⟨2,8,6⟩⟩ : SwitchMode) where
  seeds := allGraphSeeds58
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough58 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive58 seed hs) w hw)
  boxes := items13
  cover := by rw [allWeights58,itemBoxes13]; exact covers58
  checked := checkedItems13
def allMode14 : CheckedMode (⟨58,⟨3,6,7⟩⟩ : SwitchMode) where
  seeds := allGraphSeeds58
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough58 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive58 seed hs) w hw)
  boxes := items14
  cover := by rw [allWeights58,itemBoxes14]; exact covers58
  checked := checkedItems14
def allMode15 : CheckedMode (⟨58,⟨4,4,8⟩⟩ : SwitchMode) where
  seeds := allGraphSeeds58
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough58 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive58 seed hs) w hw)
  boxes := items15
  cover := by rw [allWeights58,itemBoxes15]; exact covers58
  checked := checkedItems15
def allMode16 : CheckedMode (⟨58,⟨5,2,9⟩⟩ : SwitchMode) where
  seeds := allGraphSeeds58
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough58 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive58 seed hs) w hw)
  boxes := items16
  cover := by rw [allWeights58,itemBoxes16]; exact covers58
  checked := checkedItems16
def allMode17 : CheckedMode (⟨58,⟨6,0,10⟩⟩ : SwitchMode) where
  seeds := allGraphSeeds58
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough58 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive58 seed hs) w hw)
  boxes := items17
  cover := by rw [allWeights58,itemBoxes17]; exact covers58
  checked := checkedItems17
def allMode18 : CheckedMode (⟨59,⟨0,13,3⟩⟩ : SwitchMode) where
  seeds := allGraphSeeds59
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough59 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive59 seed hs) w hw)
  boxes := items18
  cover := by rw [allWeights59,itemBoxes18]; exact covers59
  checked := checkedItems18
def allMode19 : CheckedMode (⟨59,⟨1,11,4⟩⟩ : SwitchMode) where
  seeds := allGraphSeeds59
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough59 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive59 seed hs) w hw)
  boxes := items19
  cover := by rw [allWeights59,itemBoxes19]; exact covers59
  checked := checkedItems19
def allMode20 : CheckedMode (⟨59,⟨2,9,5⟩⟩ : SwitchMode) where
  seeds := allGraphSeeds59
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough59 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive59 seed hs) w hw)
  boxes := items20
  cover := by rw [allWeights59,itemBoxes20]; exact covers59
  checked := checkedItems20
def allMode21 : CheckedMode (⟨59,⟨3,7,6⟩⟩ : SwitchMode) where
  seeds := allGraphSeeds59
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough59 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive59 seed hs) w hw)
  boxes := items21
  cover := by rw [allWeights59,itemBoxes21]; exact covers59
  checked := checkedItems21
def allMode22 : CheckedMode (⟨59,⟨4,5,7⟩⟩ : SwitchMode) where
  seeds := allGraphSeeds59
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough59 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive59 seed hs) w hw)
  boxes := items22
  cover := by rw [allWeights59,itemBoxes22]; exact covers59
  checked := checkedItems22
def allMode23 : CheckedMode (⟨59,⟨5,3,8⟩⟩ : SwitchMode) where
  seeds := allGraphSeeds59
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough59 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive59 seed hs) w hw)
  boxes := items23
  cover := by rw [allWeights59,itemBoxes23]; exact covers59
  checked := checkedItems23
def allMode24 : CheckedMode (⟨59,⟨6,1,9⟩⟩ : SwitchMode) where
  seeds := allGraphSeeds59
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough59 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive59 seed hs) w hw)
  boxes := items24
  cover := by rw [allWeights59,itemBoxes24]; exact covers59
  checked := checkedItems24
theorem allCovered (mode : SwitchMode) (hm : mode ∈ allCandidateModes) : Nonempty (CheckedMode mode) := by
  have found : mode ∈ modes := List.mem_toFinset.mp (exactModes ▸ List.mem_toFinset.mpr hm)
  simp only [modes,List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨allMode0⟩
  · exact ⟨allMode1⟩
  · exact ⟨allMode2⟩
  · exact ⟨allMode3⟩
  · exact ⟨allMode4⟩
  · exact ⟨allMode5⟩
  · exact ⟨allMode6⟩
  · exact ⟨allMode7⟩
  · exact ⟨allMode8⟩
  · exact ⟨allMode9⟩
  · exact ⟨allMode10⟩
  · exact ⟨allMode11⟩
  · exact ⟨allMode12⟩
  · exact ⟨allMode13⟩
  · exact ⟨allMode14⟩
  · exact ⟨allMode15⟩
  · exact ⟨allMode16⟩
  · exact ⟨allMode17⟩
  · exact ⟨allMode18⟩
  · exact ⟨allMode19⟩
  · exact ⟨allMode20⟩
  · exact ⟨allMode21⟩
  · exact ⟨allMode22⟩
  · exact ⟨allMode23⟩
  · exact ⟨allMode24⟩
theorem maximum_eight_impossible_91 (G : SimpleGraph V)
    (tf : G.CliqueFree 3) (m : G.edgeFinset.card = 91) (bad : ∀ c, 52 ≤ loss G c univ)
    (minimum : ∀ a, 6 ≤ G.degree a) (maximum : ∀ a, G.degree a ≤ 8)
    (saturated : ∀ a b, a ≠ b → ¬ G.Adj a b → ∃ y, G.Adj a y ∧ G.Adj b y) : False := by
  by_cases k : 1 ≤ (univ.filter (fun a => G.degree a = 6)).card
  · obtain ⟨v,dv,mode,_⟩ := choose_degree_eight_mode_91 G tf m bad minimum maximum k
    obtain ⟨checked⟩ := allCovered _ mode
    exact CheckedMode.eliminates_91 G tf m bad minimum maximum saturated v dv checked
  · have minSeven (a : V) : 7 ≤ G.degree a := by
      have low := minimum a
      by_contra! h
      have deg : G.degree a = 6 := by omega
      exact k (card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,deg⟩⟩)
    exact minimum_seven_impossible_at_91 G tf m bad minSeven (fun a => (maximum a).trans (by decide)) saturated
end Erdos23SwitchSat
#print axioms Erdos23SwitchSat.maximum_eight_impossible_91
