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
import WeightedSwitchHighDuals0
import WeightedSwitchHighDuals1
namespace Erdos23SwitchSat
open Finset SimpleGraph N5Reduction WeightedSwitchHigh
open scoped Classical
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace HighSixReplay

def allGraphSeeds57 : List GraphSeed := [WeakH56Min00.seed,WeakH57Min03.seed,twoFourSeed,WeakH57Min00.seed,WeakH56Min12.seed,oneThreeSeed,WeakH56Min02.seed,WeakH56Min09.seed,WeakH57Min13.seed,WeakH56Min07.seed,WeakH56Min11.seed,WeakH56Min01.seed,WeakH57Min06.seed,WeakH56Min15.seed,WeakH57Min05.seed,WeakH56Min16.seed,WeakH56Min04.seed,WeakH57Min04.seed,H56Seed05.seed,WeakH57Min07.seed,WeakH56Min13.seed,WeakH57Min08.seed,H57Seed13.seed]
theorem allWeights57 : allGraphSeeds57.map GraphSeed.weights = seeds57 := rfl
theorem allEnough57 : allGraphSeeds57.all (fun seed => decide (66-57 ≤ seed.target)) = true := by decide +kernel
theorem allPositive57 : allGraphSeeds57.all (fun seed => seed.weights.all (fun w => decide (1 ≤ w))) = true := by decide +kernel
def allGraphSeeds58 : List GraphSeed := [WeakH56Min00.seed,WeakH57Min03.seed,twoFourSeed,WeakH57Min00.seed,ramseyEightSeed,WeakH58Min03.seed,WeakH56Min12.seed,WeakH58Min04.seed,oneThreeSeed,WeakH56Min02.seed,WeakH58Min01.seed,WeakH56Min09.seed,WeakH57Min13.seed,WeakH56Min07.seed,WeakH56Min11.seed,WeakH58Min06.seed,WeakH56Min01.seed,WeakH58Min02.seed,WeakH57Min06.seed,WeakH58Min00.seed,WeakH56Min15.seed,WeakH57Min05.seed,WeakH56Min16.seed,WeakH56Min04.seed,WeakH57Min04.seed,WeakH58Min05.seed,H56Seed05.seed,WeakH57Min07.seed,WeakH56Min13.seed,WeakH57Min08.seed,H57Seed13.seed]
theorem allWeights58 : allGraphSeeds58.map GraphSeed.weights = seeds58 := rfl
theorem allEnough58 : allGraphSeeds58.all (fun seed => decide (66-58 ≤ seed.target)) = true := by decide +kernel
theorem allPositive58 : allGraphSeeds58.all (fun seed => seed.weights.all (fun w => decide (1 ≤ w))) = true := by decide +kernel
def allGraphSeeds59 : List GraphSeed := [WeakH56Min00.seed,WeakH57Min03.seed,twoFourSeed,WeakH57Min00.seed,ramseyEightSeed,WeakH58Min03.seed,WeakH56Min12.seed,WeakH59Min00.seed,WeakH58Min04.seed,oneThreeSeed,WeakH56Min02.seed,WeakH58Min01.seed,WeakH56Min09.seed,WeakH57Min13.seed,WeakH56Min07.seed,WeakH56Min11.seed,WeakH58Min06.seed,WeakH56Min01.seed,WeakH58Min02.seed,WeakH57Min06.seed,WeakH58Min00.seed,WeakH56Min15.seed,WeakH59Min01.seed,ramseySevenSeed,WeakH57Min05.seed,WeakH56Min16.seed,WeakH56Min04.seed,WeakH57Min04.seed,WeakH58Min05.seed,H56Seed05.seed,WeakH57Min07.seed,WeakH56Min13.seed,WeakH59Min04.seed,WeakH57Min08.seed,H57Seed13.seed]
theorem allWeights59 : allGraphSeeds59.map GraphSeed.weights = seeds59 := rfl
theorem allEnough59 : allGraphSeeds59.all (fun seed => decide (66-59 ≤ seed.target)) = true := by decide +kernel
theorem allPositive59 : allGraphSeeds59.all (fun seed => seed.weights.all (fun w => decide (1 ≤ w))) = true := by decide +kernel
def allMode0 : CheckedMode (⟨57,⟨3,5,8⟩⟩ : SwitchMode) where
  seeds := allGraphSeeds57
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough57 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive57 seed hs) w hw)
  boxes := items0
  cover := by rw [allWeights57,itemBoxes0]; exact covers57
  checked := checkedItems0
def allMode1 : CheckedMode (⟨57,⟨4,3,9⟩⟩ : SwitchMode) where
  seeds := allGraphSeeds57
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough57 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive57 seed hs) w hw)
  boxes := items1
  cover := by rw [allWeights57,itemBoxes1]; exact covers57
  checked := checkedItems1
def allMode2 : CheckedMode (⟨57,⟨5,1,10⟩⟩ : SwitchMode) where
  seeds := allGraphSeeds57
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough57 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive57 seed hs) w hw)
  boxes := items2
  cover := by rw [allWeights57,itemBoxes2]; exact covers57
  checked := checkedItems2
def allMode3 : CheckedMode (⟨58,⟨3,6,7⟩⟩ : SwitchMode) where
  seeds := allGraphSeeds58
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough58 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive58 seed hs) w hw)
  boxes := items3
  cover := by rw [allWeights58,itemBoxes3]; exact covers58
  checked := checkedItems3
def allMode4 : CheckedMode (⟨58,⟨4,4,8⟩⟩ : SwitchMode) where
  seeds := allGraphSeeds58
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough58 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive58 seed hs) w hw)
  boxes := items4
  cover := by rw [allWeights58,itemBoxes4]; exact covers58
  checked := checkedItems4
def allMode5 : CheckedMode (⟨58,⟨5,2,9⟩⟩ : SwitchMode) where
  seeds := allGraphSeeds58
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough58 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive58 seed hs) w hw)
  boxes := items5
  cover := by rw [allWeights58,itemBoxes5]; exact covers58
  checked := checkedItems5
def allMode6 : CheckedMode (⟨58,⟨6,0,10⟩⟩ : SwitchMode) where
  seeds := allGraphSeeds58
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough58 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive58 seed hs) w hw)
  boxes := items6
  cover := by rw [allWeights58,itemBoxes6]; exact covers58
  checked := checkedItems6
def allMode7 : CheckedMode (⟨59,⟨4,5,7⟩⟩ : SwitchMode) where
  seeds := allGraphSeeds59
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough59 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive59 seed hs) w hw)
  boxes := items7
  cover := by rw [allWeights59,itemBoxes7]; exact covers59
  checked := checkedItems7
def allMode8 : CheckedMode (⟨59,⟨5,3,8⟩⟩ : SwitchMode) where
  seeds := allGraphSeeds59
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough59 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive59 seed hs) w hw)
  boxes := items8
  cover := by rw [allWeights59,itemBoxes8]; exact covers59
  checked := checkedItems8
def allMode9 : CheckedMode (⟨59,⟨6,1,9⟩⟩ : SwitchMode) where
  seeds := allGraphSeeds59
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough59 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive59 seed hs) w hw)
  boxes := items9
  cover := by rw [allWeights59,itemBoxes9]; exact covers59
  checked := checkedItems9
theorem allCovered (mode : SwitchMode) (hm : mode ∈ candidateModes) (high : 57 ≤ mode.mass) : Nonempty (CheckedMode mode) := by
  have hit : mode ∈ candidateModes.filter (fun s => decide (57 ≤ s.mass)) := List.mem_filter.mpr ⟨hm,decide_eq_true high⟩
  have found : mode ∈ modes := List.mem_toFinset.mp (exactModes ▸ List.mem_toFinset.mpr hit)
  simp only [modes,List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end HighSixReplay

theorem many_degree_six_impossible_91 (G : SimpleGraph V)
    (tf : G.CliqueFree 3) (m : G.edgeFinset.card = 91) (bad : ∀ c, 52 ≤ loss G c univ)
    (minimum : ∀ a, 6 ≤ G.degree a) (maximum : ∀ a, G.degree a ≤ 8)
    (saturated : ∀ a b, a ≠ b → ¬ G.Adj a b → ∃ y, G.Adj a y ∧ G.Adj b y)
    (many : 6 ≤ (univ.filter (fun a => G.degree a = 6)).card) : False := by
  obtain ⟨v,dv,_,choose⟩ := choose_degree_eight_mode_91 G tf m bad minimum maximum (by omega)
  obtain ⟨mass,mode⟩ := choose many
  obtain ⟨checked⟩ := HighSixReplay.allCovered _ mode mass
  exact CheckedMode.eliminates_91 G tf m bad minimum maximum saturated v dv checked
end Erdos23SwitchSat
#print axioms Erdos23SwitchSat.many_degree_six_impossible_91


