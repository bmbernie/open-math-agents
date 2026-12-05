import WeightedSwitchMinFiveEliminate
import WeightedSwitchMinFiveModes
import WeightedSwitchAnalytic
import WeightedSwitchMinFiveSmallSeeds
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
import WeightedSwitchMinFiveSeed01
import WeightedSwitchMinFiveSeed03
import WeightedSwitchMinFiveSeed04
import WeightedSwitchMinFiveSeed06
import WeightedSwitchMinFiveSeed11
import WeightedSwitchMinFiveDuals00
import WeightedSwitchMinFiveDuals01
import WeightedSwitchMinFiveDuals02
import WeightedSwitchMinFiveDuals03
import WeightedSwitchMinFiveDuals04
import WeightedSwitchMinFiveDuals05
import WeightedSwitchMinFiveDuals06
import WeightedSwitchMinFiveDuals07
import WeightedSwitchMinFiveDuals08
import WeightedSwitchMinFiveDuals09
import WeightedSwitchMinFiveDuals10
import WeightedSwitchMinFiveDuals11
import WeightedSwitchMinFiveDuals12
import WeightedSwitchMinFiveDuals13
import WeightedSwitchMinFiveDuals14
import WeightedSwitchMinFiveDuals15
namespace Erdos23SwitchSat.MinFive
set_option maxRecDepth 95000
set_option maxHeartbeats 0
open Finset SimpleGraph N5Reduction
open scoped Classical
def graphSeeds56 : List GraphSeed := [WeakH56Min00.seed,twoFourSeed,WeakH56Min12.seed,WeakH56Min02.seed,WeakH56Min09.seed,WeakH56Min07.seed,WeakH56Min11.seed,WeakH56Min01.seed,WeakH56Min15.seed,WeakH56Min16.seed,WeakH56Min04.seed,H56Seed05.seed,WeakH56Min13.seed,H56Seed42.seed,H56Seed45.seed,H56Seed40.seed,H56Seed54.seed,H56Seed39.seed,ExtraMinH56Seed00.seed,ExtraMinH56Seed01.seed,ExtraMinH56Seed02.seed]
theorem allWeights56 : graphSeeds56.map GraphSeed.weights = seedWeights56 := rfl
theorem allEnough56 : graphSeeds56.all (fun seed => decide (66-56 ≤ seed.target)) = true := by decide +kernel
theorem allPositive56 : graphSeeds56.all (fun seed => seed.weights.all (fun w => decide (1 ≤ w))) = true := by decide +kernel
def graphSeeds57 : List GraphSeed := [WeakH56Min00.seed,WeakH57Min03.seed,twoFourSeed,WeakH57Min00.seed,WeakH56Min12.seed,oneThreeSeed,WeakH56Min02.seed,WeakH56Min09.seed,WeakH57Min13.seed,WeakH56Min07.seed,WeakH56Min11.seed,WeakH56Min01.seed,WeakH57Min06.seed,WeakH56Min15.seed,WeakH57Min05.seed,WeakH56Min16.seed,WeakH56Min04.seed,WeakH57Min04.seed,H56Seed05.seed,WeakH57Min07.seed,WeakH56Min13.seed,WeakH57Min08.seed,H57Seed13.seed,H56Seed42.seed,H56Seed45.seed,H56Seed40.seed,H56Seed54.seed,H56Seed39.seed,ExtraMinH56Seed00.seed,ExtraMinH56Seed01.seed,ExtraMinH56Seed02.seed,ExtraMinH57Seed03.seed,ExtraMinH57Seed04.seed,ExtraMinH57Seed05.seed,Min5ReducedH57Seed00.seed,Min5ReducedH57Seed01.seed]
theorem allWeights57 : graphSeeds57.map GraphSeed.weights = seedWeights57 := rfl
theorem allEnough57 : graphSeeds57.all (fun seed => decide (66-57 ≤ seed.target)) = true := by decide +kernel
theorem allPositive57 : graphSeeds57.all (fun seed => seed.weights.all (fun w => decide (1 ≤ w))) = true := by decide +kernel
def graphSeeds58 : List GraphSeed := [WeakH56Min00.seed,WeakH57Min03.seed,twoFourSeed,WeakH57Min00.seed,ramseyEightSeed,WeakH58Min03.seed,WeakH56Min12.seed,WeakH58Min04.seed,oneThreeSeed,WeakH56Min02.seed,WeakH58Min01.seed,WeakH56Min09.seed,WeakH57Min13.seed,WeakH56Min07.seed,WeakH56Min11.seed,WeakH58Min06.seed,WeakH56Min01.seed,WeakH58Min02.seed,WeakH57Min06.seed,WeakH58Min00.seed,WeakH56Min15.seed,WeakH57Min05.seed,WeakH56Min16.seed,WeakH56Min04.seed,WeakH57Min04.seed,WeakH58Min05.seed,H56Seed05.seed,WeakH57Min07.seed,WeakH56Min13.seed,WeakH57Min08.seed,H57Seed13.seed,H56Seed42.seed,H56Seed45.seed,H56Seed40.seed,H56Seed54.seed,H56Seed39.seed,ExtraMinH56Seed00.seed,ExtraMinH56Seed01.seed,ExtraMinH56Seed02.seed,ExtraMinH57Seed03.seed,ExtraMinH57Seed04.seed,ExtraMinH57Seed05.seed,ExtraMinH58Seed06.seed,Min5ReducedH57Seed00.seed,Min5ReducedH57Seed01.seed,Min5ReducedH58Seed02.seed,Min5ReducedH58Seed03.seed,Min5ReducedH58Seed04.seed]
theorem allWeights58 : graphSeeds58.map GraphSeed.weights = seedWeights58 := rfl
theorem allEnough58 : graphSeeds58.all (fun seed => decide (66-58 ≤ seed.target)) = true := by decide +kernel
theorem allPositive58 : graphSeeds58.all (fun seed => seed.weights.all (fun w => decide (1 ≤ w))) = true := by decide +kernel
def graphSeeds59 : List GraphSeed := [WeakH56Min00.seed,WeakH57Min03.seed,twoFourSeed,WeakH57Min00.seed,ramseyEightSeed,WeakH58Min03.seed,WeakH56Min12.seed,WeakH59Min00.seed,WeakH58Min04.seed,oneThreeSeed,WeakH56Min02.seed,WeakH58Min01.seed,WeakH56Min09.seed,WeakH57Min13.seed,WeakH56Min07.seed,WeakH56Min11.seed,WeakH58Min06.seed,WeakH56Min01.seed,WeakH58Min02.seed,WeakH57Min06.seed,WeakH58Min00.seed,WeakH56Min15.seed,WeakH59Min01.seed,ramseySevenSeed,WeakH57Min05.seed,WeakH56Min16.seed,WeakH56Min04.seed,WeakH57Min04.seed,WeakH58Min05.seed,H56Seed05.seed,WeakH57Min07.seed,WeakH56Min13.seed,WeakH59Min04.seed,WeakH57Min08.seed,H57Seed13.seed,H56Seed42.seed,H56Seed45.seed,H56Seed40.seed,H56Seed54.seed,H56Seed39.seed,ExtraMinH56Seed00.seed,ExtraMinH56Seed01.seed,ExtraMinH56Seed02.seed,ExtraMinH57Seed03.seed,ExtraMinH57Seed04.seed,ExtraMinH57Seed05.seed,ExtraMinH58Seed06.seed,ExtraMinH59Seed07.seed,Min5ReducedH57Seed00.seed,Min5ReducedH57Seed01.seed,Min5ReducedH58Seed02.seed,Min5ReducedH58Seed03.seed,Min5ReducedH58Seed04.seed,Min5ReducedH59Seed05.seed,Min5ReducedH59Seed06.seed]
theorem allWeights59 : graphSeeds59.map GraphSeed.weights = seedWeights59 := rfl
theorem allEnough59 : graphSeeds59.all (fun seed => decide (66-59 ≤ seed.target)) = true := by decide +kernel
theorem allPositive59 : graphSeeds59.all (fun seed => seed.weights.all (fun w => decide (1 ≤ w))) = true := by decide +kernel
def graphSeeds60 : List GraphSeed := [WeakH56Min00.seed,WeakH57Min03.seed,twoFourSeed,WeakH57Min00.seed,ramseyEightSeed,WeakH58Min03.seed,WeakH56Min12.seed,WeakH59Min00.seed,WeakH58Min04.seed,oneThreeSeed,WeakH56Min02.seed,WeakH58Min01.seed,WeakH56Min09.seed,WeakH57Min13.seed,WeakH56Min07.seed,WeakH56Min11.seed,WeakH58Min06.seed,WeakH56Min01.seed,WeakH58Min02.seed,WeakH57Min06.seed,WeakH58Min00.seed,WeakH56Min15.seed,WeakH59Min01.seed,ramseySevenSeed,WeakH57Min05.seed,WeakH56Min16.seed,WeakH56Min04.seed,WeakH57Min04.seed,WeakH58Min05.seed,H56Seed05.seed,WeakH57Min07.seed,WeakH56Min13.seed,WeakH59Min04.seed,WeakH57Min08.seed,H57Seed13.seed,H56Seed42.seed,H56Seed45.seed,H56Seed40.seed,H56Seed54.seed,H56Seed39.seed,ExtraMinH56Seed00.seed,ExtraMinH56Seed01.seed,ExtraMinH56Seed02.seed,ExtraMinH57Seed03.seed,ExtraMinH57Seed04.seed,ExtraMinH57Seed05.seed,ExtraMinH58Seed06.seed,ExtraMinH59Seed07.seed,Min5ReducedH57Seed00.seed,Min5ReducedH57Seed01.seed,Min5ReducedH58Seed02.seed,Min5ReducedH58Seed03.seed,Min5ReducedH58Seed04.seed,Min5ReducedH59Seed05.seed,Min5ReducedH59Seed06.seed,Min5ReducedH60Seed07.seed,Min5ReducedH60Seed08.seed,Min5ReducedH60Seed09.seed]
theorem allWeights60 : graphSeeds60.map GraphSeed.weights = seedWeights60 := rfl
theorem allEnough60 : graphSeeds60.all (fun seed => decide (66-60 ≤ seed.target)) = true := by decide +kernel
theorem allPositive60 : graphSeeds60.all (fun seed => seed.weights.all (fun w => decide (1 ≤ w))) = true := by decide +kernel
def graphSeeds61 : List GraphSeed := [WeakH56Min00.seed,WeakH57Min03.seed,twoFourSeed,WeakH57Min00.seed,ramseyEightSeed,WeakH58Min03.seed,WeakH56Min12.seed,WeakH59Min00.seed,WeakH58Min04.seed,oneThreeSeed,WeakH56Min02.seed,WeakH58Min01.seed,WeakH56Min09.seed,WeakH57Min13.seed,WeakH56Min07.seed,WeakH56Min11.seed,WeakH58Min06.seed,WeakH56Min01.seed,WeakH58Min02.seed,WeakH57Min06.seed,WeakH58Min00.seed,WeakH56Min15.seed,WeakH59Min01.seed,ramseySevenSeed,WeakH57Min05.seed,WeakH56Min16.seed,WeakH56Min04.seed,WeakH57Min04.seed,WeakH58Min05.seed,H56Seed05.seed,WeakH57Min07.seed,WeakH56Min13.seed,WeakH59Min04.seed,WeakH57Min08.seed,H57Seed13.seed,H56Seed42.seed,H56Seed45.seed,H56Seed40.seed,H56Seed54.seed,H56Seed39.seed,ExtraMinH56Seed00.seed,ExtraMinH56Seed01.seed,ExtraMinH56Seed02.seed,ExtraMinH57Seed03.seed,ExtraMinH57Seed04.seed,ExtraMinH57Seed05.seed,ExtraMinH58Seed06.seed,ExtraMinH59Seed07.seed,Min5ReducedH57Seed00.seed,Min5ReducedH57Seed01.seed,Min5ReducedH58Seed02.seed,Min5ReducedH58Seed03.seed,Min5ReducedH58Seed04.seed,Min5ReducedH59Seed05.seed,Min5ReducedH59Seed06.seed,Min5ReducedH60Seed07.seed,Min5ReducedH60Seed08.seed,Min5ReducedH60Seed09.seed,Min5ReducedH61Seed10.seed,Min5ReducedH61Seed11.seed]
theorem allWeights61 : graphSeeds61.map GraphSeed.weights = seedWeights61 := rfl
theorem allEnough61 : graphSeeds61.all (fun seed => decide (66-61 ≤ seed.target)) = true := by decide +kernel
theorem allPositive61 : graphSeeds61.all (fun seed => seed.weights.all (fun w => decide (1 ≤ w))) = true := by decide +kernel
def graphSeeds62 : List GraphSeed := [WeakH56Min00.seed,WeakH57Min03.seed,twoFourSeed,WeakH57Min00.seed,ramseyEightSeed,WeakH58Min03.seed,WeakH56Min12.seed,WeakH59Min00.seed,WeakH58Min04.seed,oneThreeSeed,WeakH56Min02.seed,WeakH58Min01.seed,WeakH56Min09.seed,WeakH57Min13.seed,WeakH56Min07.seed,WeakH56Min11.seed,WeakH58Min06.seed,WeakH56Min01.seed,WeakH58Min02.seed,WeakH57Min06.seed,WeakH58Min00.seed,WeakH56Min15.seed,WeakH59Min01.seed,ramseySevenSeed,WeakH57Min05.seed,WeakH56Min16.seed,WeakH56Min04.seed,WeakH57Min04.seed,WeakH58Min05.seed,H56Seed05.seed,WeakH57Min07.seed,WeakH56Min13.seed,WeakH59Min04.seed,WeakH57Min08.seed,H57Seed13.seed,H56Seed42.seed,H56Seed45.seed,H56Seed40.seed,H56Seed54.seed,H56Seed39.seed,ExtraMinH56Seed00.seed,ExtraMinH56Seed01.seed,ExtraMinH56Seed02.seed,ExtraMinH57Seed03.seed,ExtraMinH57Seed04.seed,ExtraMinH57Seed05.seed,ExtraMinH58Seed06.seed,ExtraMinH59Seed07.seed,Min5ReducedH57Seed00.seed,Min5ReducedH57Seed01.seed,Min5ReducedH58Seed02.seed,Min5ReducedH58Seed03.seed,Min5ReducedH58Seed04.seed,Min5ReducedH59Seed05.seed,Min5ReducedH59Seed06.seed,Min5ReducedH60Seed07.seed,Min5ReducedH60Seed08.seed,Min5ReducedH60Seed09.seed,Min5ReducedH61Seed10.seed,Min5ReducedH61Seed11.seed,Min5ReducedH62Seed12.seed]
theorem allWeights62 : graphSeeds62.map GraphSeed.weights = seedWeights62 := rfl
theorem allEnough62 : graphSeeds62.all (fun seed => decide (66-62 ≤ seed.target)) = true := by decide +kernel
theorem allPositive62 : graphSeeds62.all (fun seed => seed.weights.all (fun w => decide (1 ≤ w))) = true := by decide +kernel
def graphSeeds63 : List GraphSeed := [WeakH56Min00.seed,WeakH57Min03.seed,twoFourSeed,WeakH57Min00.seed,ramseyEightSeed,WeakH58Min03.seed,WeakH56Min12.seed,WeakH59Min00.seed,WeakH58Min04.seed,oneThreeSeed,WeakH56Min02.seed,WeakH58Min01.seed,WeakH56Min09.seed,WeakH57Min13.seed,WeakH56Min07.seed,WeakH56Min11.seed,WeakH58Min06.seed,WeakH56Min01.seed,WeakH58Min02.seed,WeakH57Min06.seed,WeakH58Min00.seed,WeakH56Min15.seed,WeakH59Min01.seed,ramseySevenSeed,WeakH57Min05.seed,WeakH56Min16.seed,WeakH56Min04.seed,WeakH57Min04.seed,WeakH58Min05.seed,H56Seed05.seed,WeakH57Min07.seed,WeakH56Min13.seed,WeakH59Min04.seed,WeakH57Min08.seed,H57Seed13.seed,H56Seed42.seed,H56Seed45.seed,H56Seed40.seed,H56Seed54.seed,H56Seed39.seed,ExtraMinH56Seed00.seed,ExtraMinH56Seed01.seed,ExtraMinH56Seed02.seed,ExtraMinH57Seed03.seed,ExtraMinH57Seed04.seed,ExtraMinH57Seed05.seed,ExtraMinH58Seed06.seed,ExtraMinH59Seed07.seed,Min5ReducedH57Seed00.seed,Min5ReducedH57Seed01.seed,Min5ReducedH58Seed02.seed,Min5ReducedH58Seed03.seed,Min5ReducedH58Seed04.seed,Min5ReducedH59Seed05.seed,Min5ReducedH59Seed06.seed,Min5ReducedH60Seed07.seed,Min5ReducedH60Seed08.seed,Min5ReducedH60Seed09.seed,Min5ReducedH61Seed10.seed,Min5ReducedH61Seed11.seed,Min5ReducedH62Seed12.seed]
theorem allWeights63 : graphSeeds63.map GraphSeed.weights = seedWeights63 := rfl
theorem allEnough63 : graphSeeds63.all (fun seed => decide (66-63 ≤ seed.target)) = true := by decide +kernel
theorem allPositive63 : graphSeeds63.all (fun seed => seed.weights.all (fun w => decide (1 ≤ w))) = true := by decide +kernel
def graphSeeds64 : List GraphSeed := [WeakH56Min00.seed,WeakH57Min03.seed,twoFourSeed,WeakH57Min00.seed,ramseyEightSeed,WeakH58Min03.seed,WeakH56Min12.seed,WeakH59Min00.seed,WeakH58Min04.seed,oneThreeSeed,WeakH56Min02.seed,WeakH58Min01.seed,WeakH56Min09.seed,WeakH57Min13.seed,WeakH56Min07.seed,WeakH56Min11.seed,WeakH58Min06.seed,WeakH56Min01.seed,WeakH58Min02.seed,WeakH57Min06.seed,WeakH58Min00.seed,WeakH56Min15.seed,WeakH59Min01.seed,ramseySevenSeed,WeakH57Min05.seed,WeakH56Min16.seed,WeakH56Min04.seed,WeakH57Min04.seed,WeakH58Min05.seed,H56Seed05.seed,WeakH57Min07.seed,WeakH56Min13.seed,WeakH59Min04.seed,WeakH57Min08.seed,H57Seed13.seed,H56Seed42.seed,H56Seed45.seed,H56Seed40.seed,H56Seed54.seed,H56Seed39.seed,ExtraMinH56Seed00.seed,ExtraMinH56Seed01.seed,ExtraMinH56Seed02.seed,ExtraMinH57Seed03.seed,ExtraMinH57Seed04.seed,ExtraMinH57Seed05.seed,ExtraMinH58Seed06.seed,ExtraMinH59Seed07.seed,Min5ReducedH57Seed00.seed,Min5ReducedH57Seed01.seed,Min5ReducedH58Seed02.seed,Min5ReducedH58Seed03.seed,Min5ReducedH58Seed04.seed,Min5ReducedH59Seed05.seed,Min5ReducedH59Seed06.seed,Min5ReducedH60Seed07.seed,Min5ReducedH60Seed08.seed,Min5ReducedH60Seed09.seed,Min5ReducedH61Seed10.seed,Min5ReducedH61Seed11.seed,Min5ReducedH62Seed12.seed]
theorem allWeights64 : graphSeeds64.map GraphSeed.weights = seedWeights64 := rfl
theorem allEnough64 : graphSeeds64.all (fun seed => decide (66-64 ≤ seed.target)) = true := by decide +kernel
theorem allPositive64 : graphSeeds64.all (fun seed => seed.weights.all (fun w => decide (1 ≤ w))) = true := by decide +kernel
def mode0 : CheckedMode (⟨56,⟨0,0,10,6⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds56
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough56 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive56 seed hs) w hw)
  boxes := items0
  cover := by rw [allWeights56,itemBoxes0]; exact covers56
  checked := checkedItems0
def mode1 : CheckedMode (⟨56,⟨0,1,8,7⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds56
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough56 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive56 seed hs) w hw)
  boxes := items1
  cover := by rw [allWeights56,itemBoxes1]; exact covers56
  checked := checkedItems1
def mode2 : CheckedMode (⟨56,⟨1,0,7,8⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds56
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough56 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive56 seed hs) w hw)
  boxes := items2
  cover := by rw [allWeights56,itemBoxes2]; exact covers56
  checked := checkedItems2
def mode3 : CheckedMode (⟨56,⟨1,1,5,9⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds56
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough56 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive56 seed hs) w hw)
  boxes := items3
  cover := by rw [allWeights56,itemBoxes3]; exact covers56
  checked := checkedItems3
def mode4 : CheckedMode (⟨57,⟨0,0,11,5⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds57
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough57 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive57 seed hs) w hw)
  boxes := items4
  cover := by rw [allWeights57,itemBoxes4]; exact covers57
  checked := checkedItems4
def mode5 : CheckedMode (⟨57,⟨0,1,9,6⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds57
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough57 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive57 seed hs) w hw)
  boxes := items5
  cover := by rw [allWeights57,itemBoxes5]; exact covers57
  checked := checkedItems5
def mode6 : CheckedMode (⟨57,⟨0,2,7,7⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds57
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough57 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive57 seed hs) w hw)
  boxes := items6
  cover := by rw [allWeights57,itemBoxes6]; exact covers57
  checked := checkedItems6
def mode7 : CheckedMode (⟨57,⟨0,3,5,8⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds57
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough57 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive57 seed hs) w hw)
  boxes := items7
  cover := by rw [allWeights57,itemBoxes7]; exact covers57
  checked := checkedItems7
def mode8 : CheckedMode (⟨57,⟨0,4,3,9⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds57
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough57 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive57 seed hs) w hw)
  boxes := items8
  cover := by rw [allWeights57,itemBoxes8]; exact covers57
  checked := checkedItems8
def mode9 : CheckedMode (⟨57,⟨0,5,1,10⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds57
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough57 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive57 seed hs) w hw)
  boxes := items9
  cover := by rw [allWeights57,itemBoxes9]; exact covers57
  checked := checkedItems9
def mode10 : CheckedMode (⟨57,⟨1,0,8,7⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds57
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough57 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive57 seed hs) w hw)
  boxes := items10
  cover := by rw [allWeights57,itemBoxes10]; exact covers57
  checked := checkedItems10
def mode11 : CheckedMode (⟨57,⟨1,1,6,8⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds57
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough57 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive57 seed hs) w hw)
  boxes := items11
  cover := by rw [allWeights57,itemBoxes11]; exact covers57
  checked := checkedItems11
def mode12 : CheckedMode (⟨57,⟨1,2,4,9⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds57
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough57 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive57 seed hs) w hw)
  boxes := items12
  cover := by rw [allWeights57,itemBoxes12]; exact covers57
  checked := checkedItems12
def mode13 : CheckedMode (⟨57,⟨1,3,2,10⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds57
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough57 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive57 seed hs) w hw)
  boxes := items13
  cover := by rw [allWeights57,itemBoxes13]; exact covers57
  checked := checkedItems13
def mode14 : CheckedMode (⟨57,⟨1,4,0,11⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds57
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough57 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive57 seed hs) w hw)
  boxes := items14
  cover := by rw [allWeights57,itemBoxes14]; exact covers57
  checked := checkedItems14
def mode15 : CheckedMode (⟨57,⟨2,0,5,9⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds57
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough57 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive57 seed hs) w hw)
  boxes := items15
  cover := by rw [allWeights57,itemBoxes15]; exact covers57
  checked := checkedItems15
def mode16 : CheckedMode (⟨57,⟨2,1,3,10⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds57
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough57 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive57 seed hs) w hw)
  boxes := items16
  cover := by rw [allWeights57,itemBoxes16]; exact covers57
  checked := checkedItems16
def mode17 : CheckedMode (⟨57,⟨2,2,1,11⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds57
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough57 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive57 seed hs) w hw)
  boxes := items17
  cover := by rw [allWeights57,itemBoxes17]; exact covers57
  checked := checkedItems17
def mode18 : CheckedMode (⟨57,⟨3,0,2,11⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds57
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough57 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive57 seed hs) w hw)
  boxes := items18
  cover := by rw [allWeights57,itemBoxes18]; exact covers57
  checked := checkedItems18
def mode19 : CheckedMode (⟨57,⟨3,1,0,12⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds57
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough57 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive57 seed hs) w hw)
  boxes := items19
  cover := by rw [allWeights57,itemBoxes19]; exact covers57
  checked := checkedItems19
def mode20 : CheckedMode (⟨58,⟨0,0,12,4⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds58
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough58 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive58 seed hs) w hw)
  boxes := items20
  cover := by rw [allWeights58,itemBoxes20]; exact covers58
  checked := checkedItems20
def mode21 : CheckedMode (⟨58,⟨0,1,10,5⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds58
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough58 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive58 seed hs) w hw)
  boxes := items21
  cover := by rw [allWeights58,itemBoxes21]; exact covers58
  checked := checkedItems21
def mode22 : CheckedMode (⟨58,⟨0,2,8,6⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds58
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough58 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive58 seed hs) w hw)
  boxes := items22
  cover := by rw [allWeights58,itemBoxes22]; exact covers58
  checked := checkedItems22
def mode23 : CheckedMode (⟨58,⟨0,3,6,7⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds58
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough58 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive58 seed hs) w hw)
  boxes := items23
  cover := by rw [allWeights58,itemBoxes23]; exact covers58
  checked := checkedItems23
def mode24 : CheckedMode (⟨58,⟨0,4,4,8⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds58
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough58 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive58 seed hs) w hw)
  boxes := items24
  cover := by rw [allWeights58,itemBoxes24]; exact covers58
  checked := checkedItems24
def mode25 : CheckedMode (⟨58,⟨0,5,2,9⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds58
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough58 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive58 seed hs) w hw)
  boxes := items25
  cover := by rw [allWeights58,itemBoxes25]; exact covers58
  checked := checkedItems25
def mode26 : CheckedMode (⟨58,⟨0,6,0,10⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds58
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough58 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive58 seed hs) w hw)
  boxes := items26
  cover := by rw [allWeights58,itemBoxes26]; exact covers58
  checked := checkedItems26
def mode27 : CheckedMode (⟨58,⟨1,0,9,6⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds58
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough58 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive58 seed hs) w hw)
  boxes := items27
  cover := by rw [allWeights58,itemBoxes27]; exact covers58
  checked := checkedItems27
def mode28 : CheckedMode (⟨58,⟨1,1,7,7⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds58
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough58 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive58 seed hs) w hw)
  boxes := items28
  cover := by rw [allWeights58,itemBoxes28]; exact covers58
  checked := checkedItems28
def mode29 : CheckedMode (⟨58,⟨1,2,5,8⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds58
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough58 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive58 seed hs) w hw)
  boxes := items29
  cover := by rw [allWeights58,itemBoxes29]; exact covers58
  checked := checkedItems29
def mode30 : CheckedMode (⟨58,⟨1,3,3,9⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds58
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough58 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive58 seed hs) w hw)
  boxes := items30
  cover := by rw [allWeights58,itemBoxes30]; exact covers58
  checked := checkedItems30
def mode31 : CheckedMode (⟨58,⟨1,4,1,10⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds58
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough58 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive58 seed hs) w hw)
  boxes := items31
  cover := by rw [allWeights58,itemBoxes31]; exact covers58
  checked := checkedItems31
def mode32 : CheckedMode (⟨58,⟨2,0,6,8⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds58
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough58 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive58 seed hs) w hw)
  boxes := items32
  cover := by rw [allWeights58,itemBoxes32]; exact covers58
  checked := checkedItems32
def mode33 : CheckedMode (⟨58,⟨2,1,4,9⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds58
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough58 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive58 seed hs) w hw)
  boxes := items33
  cover := by rw [allWeights58,itemBoxes33]; exact covers58
  checked := checkedItems33
def mode34 : CheckedMode (⟨58,⟨2,2,2,10⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds58
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough58 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive58 seed hs) w hw)
  boxes := items34
  cover := by rw [allWeights58,itemBoxes34]; exact covers58
  checked := checkedItems34
def mode35 : CheckedMode (⟨58,⟨2,3,0,11⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds58
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough58 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive58 seed hs) w hw)
  boxes := items35
  cover := by rw [allWeights58,itemBoxes35]; exact covers58
  checked := checkedItems35
def mode36 : CheckedMode (⟨58,⟨3,0,3,10⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds58
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough58 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive58 seed hs) w hw)
  boxes := items36
  cover := by rw [allWeights58,itemBoxes36]; exact covers58
  checked := checkedItems36
def mode37 : CheckedMode (⟨58,⟨3,1,1,11⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds58
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough58 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive58 seed hs) w hw)
  boxes := items37
  cover := by rw [allWeights58,itemBoxes37]; exact covers58
  checked := checkedItems37
def mode38 : CheckedMode (⟨58,⟨4,0,0,12⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds58
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough58 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive58 seed hs) w hw)
  boxes := items38
  cover := by rw [allWeights58,itemBoxes38]; exact covers58
  checked := checkedItems38
def mode39 : CheckedMode (⟨59,⟨0,0,13,3⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds59
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough59 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive59 seed hs) w hw)
  boxes := items39
  cover := by rw [allWeights59,itemBoxes39]; exact covers59
  checked := checkedItems39
def mode40 : CheckedMode (⟨59,⟨0,1,11,4⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds59
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough59 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive59 seed hs) w hw)
  boxes := items40
  cover := by rw [allWeights59,itemBoxes40]; exact covers59
  checked := checkedItems40
def mode41 : CheckedMode (⟨59,⟨0,2,9,5⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds59
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough59 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive59 seed hs) w hw)
  boxes := items41
  cover := by rw [allWeights59,itemBoxes41]; exact covers59
  checked := checkedItems41
def mode42 : CheckedMode (⟨59,⟨0,3,7,6⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds59
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough59 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive59 seed hs) w hw)
  boxes := items42
  cover := by rw [allWeights59,itemBoxes42]; exact covers59
  checked := checkedItems42
def mode43 : CheckedMode (⟨59,⟨0,4,5,7⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds59
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough59 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive59 seed hs) w hw)
  boxes := items43
  cover := by rw [allWeights59,itemBoxes43]; exact covers59
  checked := checkedItems43
def mode44 : CheckedMode (⟨59,⟨0,5,3,8⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds59
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough59 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive59 seed hs) w hw)
  boxes := items44
  cover := by rw [allWeights59,itemBoxes44]; exact covers59
  checked := checkedItems44
def mode45 : CheckedMode (⟨59,⟨0,6,1,9⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds59
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough59 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive59 seed hs) w hw)
  boxes := items45
  cover := by rw [allWeights59,itemBoxes45]; exact covers59
  checked := checkedItems45
def mode46 : CheckedMode (⟨59,⟨1,0,10,5⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds59
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough59 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive59 seed hs) w hw)
  boxes := items46
  cover := by rw [allWeights59,itemBoxes46]; exact covers59
  checked := checkedItems46
def mode47 : CheckedMode (⟨59,⟨1,1,8,6⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds59
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough59 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive59 seed hs) w hw)
  boxes := items47
  cover := by rw [allWeights59,itemBoxes47]; exact covers59
  checked := checkedItems47
def mode48 : CheckedMode (⟨59,⟨1,2,6,7⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds59
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough59 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive59 seed hs) w hw)
  boxes := items48
  cover := by rw [allWeights59,itemBoxes48]; exact covers59
  checked := checkedItems48
def mode49 : CheckedMode (⟨59,⟨1,3,4,8⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds59
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough59 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive59 seed hs) w hw)
  boxes := items49
  cover := by rw [allWeights59,itemBoxes49]; exact covers59
  checked := checkedItems49
def mode50 : CheckedMode (⟨59,⟨1,4,2,9⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds59
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough59 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive59 seed hs) w hw)
  boxes := items50
  cover := by rw [allWeights59,itemBoxes50]; exact covers59
  checked := checkedItems50
def mode51 : CheckedMode (⟨59,⟨1,5,0,10⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds59
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough59 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive59 seed hs) w hw)
  boxes := items51
  cover := by rw [allWeights59,itemBoxes51]; exact covers59
  checked := checkedItems51
def mode52 : CheckedMode (⟨59,⟨2,0,7,7⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds59
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough59 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive59 seed hs) w hw)
  boxes := items52
  cover := by rw [allWeights59,itemBoxes52]; exact covers59
  checked := checkedItems52
def mode53 : CheckedMode (⟨59,⟨2,1,5,8⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds59
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough59 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive59 seed hs) w hw)
  boxes := items53
  cover := by rw [allWeights59,itemBoxes53]; exact covers59
  checked := checkedItems53
def mode54 : CheckedMode (⟨59,⟨2,2,3,9⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds59
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough59 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive59 seed hs) w hw)
  boxes := items54
  cover := by rw [allWeights59,itemBoxes54]; exact covers59
  checked := checkedItems54
def mode55 : CheckedMode (⟨59,⟨2,3,1,10⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds59
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough59 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive59 seed hs) w hw)
  boxes := items55
  cover := by rw [allWeights59,itemBoxes55]; exact covers59
  checked := checkedItems55
def mode56 : CheckedMode (⟨59,⟨3,0,4,9⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds59
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough59 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive59 seed hs) w hw)
  boxes := items56
  cover := by rw [allWeights59,itemBoxes56]; exact covers59
  checked := checkedItems56
def mode57 : CheckedMode (⟨59,⟨3,1,2,10⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds59
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough59 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive59 seed hs) w hw)
  boxes := items57
  cover := by rw [allWeights59,itemBoxes57]; exact covers59
  checked := checkedItems57
def mode58 : CheckedMode (⟨59,⟨3,2,0,11⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds59
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough59 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive59 seed hs) w hw)
  boxes := items58
  cover := by rw [allWeights59,itemBoxes58]; exact covers59
  checked := checkedItems58
def mode59 : CheckedMode (⟨59,⟨4,0,1,11⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds59
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough59 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive59 seed hs) w hw)
  boxes := items59
  cover := by rw [allWeights59,itemBoxes59]; exact covers59
  checked := checkedItems59
def mode60 : CheckedMode (⟨60,⟨0,0,14,2⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds60
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough60 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive60 seed hs) w hw)
  boxes := items60
  cover := by rw [allWeights60,itemBoxes60]; exact covers60
  checked := checkedItems60
def mode61 : CheckedMode (⟨60,⟨0,1,12,3⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds60
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough60 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive60 seed hs) w hw)
  boxes := items61
  cover := by rw [allWeights60,itemBoxes61]; exact covers60
  checked := checkedItems61
def mode62 : CheckedMode (⟨60,⟨0,2,10,4⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds60
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough60 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive60 seed hs) w hw)
  boxes := items62
  cover := by rw [allWeights60,itemBoxes62]; exact covers60
  checked := checkedItems62
def mode63 : CheckedMode (⟨60,⟨0,3,8,5⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds60
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough60 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive60 seed hs) w hw)
  boxes := items63
  cover := by rw [allWeights60,itemBoxes63]; exact covers60
  checked := checkedItems63
def mode64 : CheckedMode (⟨60,⟨0,4,6,6⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds60
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough60 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive60 seed hs) w hw)
  boxes := items64
  cover := by rw [allWeights60,itemBoxes64]; exact covers60
  checked := checkedItems64
def mode65 : CheckedMode (⟨60,⟨0,5,4,7⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds60
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough60 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive60 seed hs) w hw)
  boxes := items65
  cover := by rw [allWeights60,itemBoxes65]; exact covers60
  checked := checkedItems65
def mode66 : CheckedMode (⟨60,⟨0,6,2,8⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds60
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough60 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive60 seed hs) w hw)
  boxes := items66
  cover := by rw [allWeights60,itemBoxes66]; exact covers60
  checked := checkedItems66
def mode67 : CheckedMode (⟨60,⟨0,7,0,9⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds60
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough60 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive60 seed hs) w hw)
  boxes := items67
  cover := by rw [allWeights60,itemBoxes67]; exact covers60
  checked := checkedItems67
def mode68 : CheckedMode (⟨60,⟨1,0,11,4⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds60
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough60 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive60 seed hs) w hw)
  boxes := items68
  cover := by rw [allWeights60,itemBoxes68]; exact covers60
  checked := checkedItems68
def mode69 : CheckedMode (⟨60,⟨1,1,9,5⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds60
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough60 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive60 seed hs) w hw)
  boxes := items69
  cover := by rw [allWeights60,itemBoxes69]; exact covers60
  checked := checkedItems69
def mode70 : CheckedMode (⟨60,⟨1,2,7,6⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds60
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough60 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive60 seed hs) w hw)
  boxes := items70
  cover := by rw [allWeights60,itemBoxes70]; exact covers60
  checked := checkedItems70
def mode71 : CheckedMode (⟨60,⟨1,3,5,7⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds60
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough60 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive60 seed hs) w hw)
  boxes := items71
  cover := by rw [allWeights60,itemBoxes71]; exact covers60
  checked := checkedItems71
def mode72 : CheckedMode (⟨60,⟨1,4,3,8⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds60
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough60 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive60 seed hs) w hw)
  boxes := items72
  cover := by rw [allWeights60,itemBoxes72]; exact covers60
  checked := checkedItems72
def mode73 : CheckedMode (⟨60,⟨1,5,1,9⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds60
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough60 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive60 seed hs) w hw)
  boxes := items73
  cover := by rw [allWeights60,itemBoxes73]; exact covers60
  checked := checkedItems73
def mode74 : CheckedMode (⟨60,⟨2,0,8,6⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds60
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough60 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive60 seed hs) w hw)
  boxes := items74
  cover := by rw [allWeights60,itemBoxes74]; exact covers60
  checked := checkedItems74
def mode75 : CheckedMode (⟨60,⟨2,1,6,7⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds60
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough60 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive60 seed hs) w hw)
  boxes := items75
  cover := by rw [allWeights60,itemBoxes75]; exact covers60
  checked := checkedItems75
def mode76 : CheckedMode (⟨60,⟨2,2,4,8⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds60
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough60 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive60 seed hs) w hw)
  boxes := items76
  cover := by rw [allWeights60,itemBoxes76]; exact covers60
  checked := checkedItems76
def mode77 : CheckedMode (⟨60,⟨2,3,2,9⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds60
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough60 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive60 seed hs) w hw)
  boxes := items77
  cover := by rw [allWeights60,itemBoxes77]; exact covers60
  checked := checkedItems77
def mode78 : CheckedMode (⟨60,⟨2,4,0,10⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds60
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough60 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive60 seed hs) w hw)
  boxes := items78
  cover := by rw [allWeights60,itemBoxes78]; exact covers60
  checked := checkedItems78
def mode79 : CheckedMode (⟨60,⟨3,0,5,8⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds60
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough60 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive60 seed hs) w hw)
  boxes := items79
  cover := by rw [allWeights60,itemBoxes79]; exact covers60
  checked := checkedItems79
def mode80 : CheckedMode (⟨60,⟨3,1,3,9⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds60
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough60 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive60 seed hs) w hw)
  boxes := items80
  cover := by rw [allWeights60,itemBoxes80]; exact covers60
  checked := checkedItems80
def mode81 : CheckedMode (⟨60,⟨3,2,1,10⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds60
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough60 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive60 seed hs) w hw)
  boxes := items81
  cover := by rw [allWeights60,itemBoxes81]; exact covers60
  checked := checkedItems81
def mode82 : CheckedMode (⟨60,⟨4,0,2,10⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds60
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough60 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive60 seed hs) w hw)
  boxes := items82
  cover := by rw [allWeights60,itemBoxes82]; exact covers60
  checked := checkedItems82
def mode83 : CheckedMode (⟨60,⟨4,1,0,11⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds60
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough60 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive60 seed hs) w hw)
  boxes := items83
  cover := by rw [allWeights60,itemBoxes83]; exact covers60
  checked := checkedItems83
def mode84 : CheckedMode (⟨61,⟨0,0,15,1⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds61
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough61 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive61 seed hs) w hw)
  boxes := items84
  cover := by rw [allWeights61,itemBoxes84]; exact covers61
  checked := checkedItems84
def mode85 : CheckedMode (⟨61,⟨0,1,13,2⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds61
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough61 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive61 seed hs) w hw)
  boxes := items85
  cover := by rw [allWeights61,itemBoxes85]; exact covers61
  checked := checkedItems85
def mode86 : CheckedMode (⟨61,⟨0,2,11,3⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds61
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough61 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive61 seed hs) w hw)
  boxes := items86
  cover := by rw [allWeights61,itemBoxes86]; exact covers61
  checked := checkedItems86
def mode87 : CheckedMode (⟨61,⟨0,3,9,4⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds61
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough61 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive61 seed hs) w hw)
  boxes := items87
  cover := by rw [allWeights61,itemBoxes87]; exact covers61
  checked := checkedItems87
def mode88 : CheckedMode (⟨61,⟨0,4,7,5⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds61
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough61 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive61 seed hs) w hw)
  boxes := items88
  cover := by rw [allWeights61,itemBoxes88]; exact covers61
  checked := checkedItems88
def mode89 : CheckedMode (⟨61,⟨0,5,5,6⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds61
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough61 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive61 seed hs) w hw)
  boxes := items89
  cover := by rw [allWeights61,itemBoxes89]; exact covers61
  checked := checkedItems89
def mode90 : CheckedMode (⟨61,⟨0,6,3,7⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds61
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough61 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive61 seed hs) w hw)
  boxes := items90
  cover := by rw [allWeights61,itemBoxes90]; exact covers61
  checked := checkedItems90
def mode91 : CheckedMode (⟨61,⟨0,7,1,8⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds61
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough61 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive61 seed hs) w hw)
  boxes := items91
  cover := by rw [allWeights61,itemBoxes91]; exact covers61
  checked := checkedItems91
def mode92 : CheckedMode (⟨61,⟨1,0,12,3⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds61
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough61 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive61 seed hs) w hw)
  boxes := items92
  cover := by rw [allWeights61,itemBoxes92]; exact covers61
  checked := checkedItems92
def mode93 : CheckedMode (⟨61,⟨1,1,10,4⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds61
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough61 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive61 seed hs) w hw)
  boxes := items93
  cover := by rw [allWeights61,itemBoxes93]; exact covers61
  checked := checkedItems93
def mode94 : CheckedMode (⟨61,⟨1,2,8,5⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds61
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough61 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive61 seed hs) w hw)
  boxes := items94
  cover := by rw [allWeights61,itemBoxes94]; exact covers61
  checked := checkedItems94
def mode95 : CheckedMode (⟨61,⟨1,3,6,6⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds61
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough61 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive61 seed hs) w hw)
  boxes := items95
  cover := by rw [allWeights61,itemBoxes95]; exact covers61
  checked := checkedItems95
def mode96 : CheckedMode (⟨61,⟨1,4,4,7⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds61
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough61 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive61 seed hs) w hw)
  boxes := items96
  cover := by rw [allWeights61,itemBoxes96]; exact covers61
  checked := checkedItems96
def mode97 : CheckedMode (⟨61,⟨1,5,2,8⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds61
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough61 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive61 seed hs) w hw)
  boxes := items97
  cover := by rw [allWeights61,itemBoxes97]; exact covers61
  checked := checkedItems97
def mode98 : CheckedMode (⟨61,⟨1,6,0,9⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds61
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough61 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive61 seed hs) w hw)
  boxes := items98
  cover := by rw [allWeights61,itemBoxes98]; exact covers61
  checked := checkedItems98
def mode99 : CheckedMode (⟨61,⟨2,0,9,5⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds61
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough61 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive61 seed hs) w hw)
  boxes := items99
  cover := by rw [allWeights61,itemBoxes99]; exact covers61
  checked := checkedItems99
def mode100 : CheckedMode (⟨61,⟨2,1,7,6⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds61
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough61 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive61 seed hs) w hw)
  boxes := items100
  cover := by rw [allWeights61,itemBoxes100]; exact covers61
  checked := checkedItems100
def mode101 : CheckedMode (⟨61,⟨2,2,5,7⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds61
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough61 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive61 seed hs) w hw)
  boxes := items101
  cover := by rw [allWeights61,itemBoxes101]; exact covers61
  checked := checkedItems101
def mode102 : CheckedMode (⟨61,⟨2,3,3,8⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds61
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough61 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive61 seed hs) w hw)
  boxes := items102
  cover := by rw [allWeights61,itemBoxes102]; exact covers61
  checked := checkedItems102
def mode103 : CheckedMode (⟨61,⟨2,4,1,9⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds61
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough61 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive61 seed hs) w hw)
  boxes := items103
  cover := by rw [allWeights61,itemBoxes103]; exact covers61
  checked := checkedItems103
def mode104 : CheckedMode (⟨61,⟨3,0,6,7⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds61
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough61 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive61 seed hs) w hw)
  boxes := items104
  cover := by rw [allWeights61,itemBoxes104]; exact covers61
  checked := checkedItems104
def mode105 : CheckedMode (⟨61,⟨3,1,4,8⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds61
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough61 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive61 seed hs) w hw)
  boxes := items105
  cover := by rw [allWeights61,itemBoxes105]; exact covers61
  checked := checkedItems105
def mode106 : CheckedMode (⟨61,⟨3,2,2,9⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds61
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough61 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive61 seed hs) w hw)
  boxes := items106
  cover := by rw [allWeights61,itemBoxes106]; exact covers61
  checked := checkedItems106
def mode107 : CheckedMode (⟨61,⟨3,3,0,10⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds61
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough61 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive61 seed hs) w hw)
  boxes := items107
  cover := by rw [allWeights61,itemBoxes107]; exact covers61
  checked := checkedItems107
def mode108 : CheckedMode (⟨61,⟨4,0,3,9⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds61
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough61 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive61 seed hs) w hw)
  boxes := items108
  cover := by rw [allWeights61,itemBoxes108]; exact covers61
  checked := checkedItems108
def mode109 : CheckedMode (⟨61,⟨4,1,1,10⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds61
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough61 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive61 seed hs) w hw)
  boxes := items109
  cover := by rw [allWeights61,itemBoxes109]; exact covers61
  checked := checkedItems109
def mode110 : CheckedMode (⟨61,⟨5,0,0,11⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds61
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough61 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive61 seed hs) w hw)
  boxes := items110
  cover := by rw [allWeights61,itemBoxes110]; exact covers61
  checked := checkedItems110
def mode111 : CheckedMode (⟨62,⟨1,0,13,2⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds62
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough62 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive62 seed hs) w hw)
  boxes := items111
  cover := by rw [allWeights62,itemBoxes111]; exact covers62
  checked := checkedItems111
def mode112 : CheckedMode (⟨62,⟨1,1,11,3⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds62
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough62 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive62 seed hs) w hw)
  boxes := items112
  cover := by rw [allWeights62,itemBoxes112]; exact covers62
  checked := checkedItems112
def mode113 : CheckedMode (⟨62,⟨1,2,9,4⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds62
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough62 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive62 seed hs) w hw)
  boxes := items113
  cover := by rw [allWeights62,itemBoxes113]; exact covers62
  checked := checkedItems113
def mode114 : CheckedMode (⟨62,⟨1,3,7,5⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds62
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough62 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive62 seed hs) w hw)
  boxes := items114
  cover := by rw [allWeights62,itemBoxes114]; exact covers62
  checked := checkedItems114
def mode115 : CheckedMode (⟨62,⟨1,4,5,6⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds62
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough62 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive62 seed hs) w hw)
  boxes := items115
  cover := by rw [allWeights62,itemBoxes115]; exact covers62
  checked := checkedItems115
def mode116 : CheckedMode (⟨62,⟨1,5,3,7⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds62
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough62 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive62 seed hs) w hw)
  boxes := items116
  cover := by rw [allWeights62,itemBoxes116]; exact covers62
  checked := checkedItems116
def mode117 : CheckedMode (⟨62,⟨1,6,1,8⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds62
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough62 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive62 seed hs) w hw)
  boxes := items117
  cover := by rw [allWeights62,itemBoxes117]; exact covers62
  checked := checkedItems117
def mode118 : CheckedMode (⟨62,⟨2,0,10,4⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds62
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough62 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive62 seed hs) w hw)
  boxes := items118
  cover := by rw [allWeights62,itemBoxes118]; exact covers62
  checked := checkedItems118
def mode119 : CheckedMode (⟨62,⟨2,1,8,5⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds62
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough62 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive62 seed hs) w hw)
  boxes := items119
  cover := by rw [allWeights62,itemBoxes119]; exact covers62
  checked := checkedItems119
def mode120 : CheckedMode (⟨62,⟨2,2,6,6⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds62
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough62 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive62 seed hs) w hw)
  boxes := items120
  cover := by rw [allWeights62,itemBoxes120]; exact covers62
  checked := checkedItems120
def mode121 : CheckedMode (⟨62,⟨2,3,4,7⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds62
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough62 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive62 seed hs) w hw)
  boxes := items121
  cover := by rw [allWeights62,itemBoxes121]; exact covers62
  checked := checkedItems121
def mode122 : CheckedMode (⟨62,⟨2,4,2,8⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds62
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough62 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive62 seed hs) w hw)
  boxes := items122
  cover := by rw [allWeights62,itemBoxes122]; exact covers62
  checked := checkedItems122
def mode123 : CheckedMode (⟨62,⟨2,5,0,9⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds62
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough62 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive62 seed hs) w hw)
  boxes := items123
  cover := by rw [allWeights62,itemBoxes123]; exact covers62
  checked := checkedItems123
def mode124 : CheckedMode (⟨62,⟨3,0,7,6⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds62
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough62 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive62 seed hs) w hw)
  boxes := items124
  cover := by rw [allWeights62,itemBoxes124]; exact covers62
  checked := checkedItems124
def mode125 : CheckedMode (⟨62,⟨3,1,5,7⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds62
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough62 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive62 seed hs) w hw)
  boxes := items125
  cover := by rw [allWeights62,itemBoxes125]; exact covers62
  checked := checkedItems125
def mode126 : CheckedMode (⟨62,⟨3,2,3,8⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds62
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough62 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive62 seed hs) w hw)
  boxes := items126
  cover := by rw [allWeights62,itemBoxes126]; exact covers62
  checked := checkedItems126
def mode127 : CheckedMode (⟨62,⟨3,3,1,9⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds62
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough62 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive62 seed hs) w hw)
  boxes := items127
  cover := by rw [allWeights62,itemBoxes127]; exact covers62
  checked := checkedItems127
def mode128 : CheckedMode (⟨62,⟨4,0,4,8⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds62
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough62 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive62 seed hs) w hw)
  boxes := items128
  cover := by rw [allWeights62,itemBoxes128]; exact covers62
  checked := checkedItems128
def mode129 : CheckedMode (⟨62,⟨4,1,2,9⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds62
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough62 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive62 seed hs) w hw)
  boxes := items129
  cover := by rw [allWeights62,itemBoxes129]; exact covers62
  checked := checkedItems129
def mode130 : CheckedMode (⟨62,⟨4,2,0,10⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds62
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough62 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive62 seed hs) w hw)
  boxes := items130
  cover := by rw [allWeights62,itemBoxes130]; exact covers62
  checked := checkedItems130
def mode131 : CheckedMode (⟨62,⟨5,0,1,10⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds62
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough62 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive62 seed hs) w hw)
  boxes := items131
  cover := by rw [allWeights62,itemBoxes131]; exact covers62
  checked := checkedItems131
def mode132 : CheckedMode (⟨63,⟨1,0,14,1⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds63
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough63 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive63 seed hs) w hw)
  boxes := items132
  cover := by rw [allWeights63,itemBoxes132]; exact covers63
  checked := checkedItems132
def mode133 : CheckedMode (⟨63,⟨1,1,12,2⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds63
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough63 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive63 seed hs) w hw)
  boxes := items133
  cover := by rw [allWeights63,itemBoxes133]; exact covers63
  checked := checkedItems133
def mode134 : CheckedMode (⟨63,⟨1,2,10,3⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds63
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough63 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive63 seed hs) w hw)
  boxes := items134
  cover := by rw [allWeights63,itemBoxes134]; exact covers63
  checked := checkedItems134
def mode135 : CheckedMode (⟨63,⟨1,3,8,4⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds63
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough63 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive63 seed hs) w hw)
  boxes := items135
  cover := by rw [allWeights63,itemBoxes135]; exact covers63
  checked := checkedItems135
def mode136 : CheckedMode (⟨63,⟨1,4,6,5⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds63
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough63 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive63 seed hs) w hw)
  boxes := items136
  cover := by rw [allWeights63,itemBoxes136]; exact covers63
  checked := checkedItems136
def mode137 : CheckedMode (⟨63,⟨1,5,4,6⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds63
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough63 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive63 seed hs) w hw)
  boxes := items137
  cover := by rw [allWeights63,itemBoxes137]; exact covers63
  checked := checkedItems137
def mode138 : CheckedMode (⟨63,⟨1,6,2,7⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds63
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough63 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive63 seed hs) w hw)
  boxes := items138
  cover := by rw [allWeights63,itemBoxes138]; exact covers63
  checked := checkedItems138
def mode139 : CheckedMode (⟨63,⟨1,7,0,8⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds63
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough63 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive63 seed hs) w hw)
  boxes := items139
  cover := by rw [allWeights63,itemBoxes139]; exact covers63
  checked := checkedItems139
def mode140 : CheckedMode (⟨63,⟨2,0,11,3⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds63
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough63 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive63 seed hs) w hw)
  boxes := items140
  cover := by rw [allWeights63,itemBoxes140]; exact covers63
  checked := checkedItems140
def mode141 : CheckedMode (⟨63,⟨2,1,9,4⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds63
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough63 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive63 seed hs) w hw)
  boxes := items141
  cover := by rw [allWeights63,itemBoxes141]; exact covers63
  checked := checkedItems141
def mode142 : CheckedMode (⟨63,⟨2,2,7,5⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds63
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough63 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive63 seed hs) w hw)
  boxes := items142
  cover := by rw [allWeights63,itemBoxes142]; exact covers63
  checked := checkedItems142
def mode143 : CheckedMode (⟨63,⟨2,3,5,6⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds63
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough63 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive63 seed hs) w hw)
  boxes := items143
  cover := by rw [allWeights63,itemBoxes143]; exact covers63
  checked := checkedItems143
def mode144 : CheckedMode (⟨63,⟨2,4,3,7⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds63
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough63 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive63 seed hs) w hw)
  boxes := items144
  cover := by rw [allWeights63,itemBoxes144]; exact covers63
  checked := checkedItems144
def mode145 : CheckedMode (⟨63,⟨2,5,1,8⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds63
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough63 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive63 seed hs) w hw)
  boxes := items145
  cover := by rw [allWeights63,itemBoxes145]; exact covers63
  checked := checkedItems145
def mode146 : CheckedMode (⟨63,⟨3,0,8,5⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds63
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough63 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive63 seed hs) w hw)
  boxes := items146
  cover := by rw [allWeights63,itemBoxes146]; exact covers63
  checked := checkedItems146
def mode147 : CheckedMode (⟨63,⟨3,1,6,6⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds63
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough63 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive63 seed hs) w hw)
  boxes := items147
  cover := by rw [allWeights63,itemBoxes147]; exact covers63
  checked := checkedItems147
def mode148 : CheckedMode (⟨63,⟨3,2,4,7⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds63
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough63 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive63 seed hs) w hw)
  boxes := items148
  cover := by rw [allWeights63,itemBoxes148]; exact covers63
  checked := checkedItems148
def mode149 : CheckedMode (⟨63,⟨3,3,2,8⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds63
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough63 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive63 seed hs) w hw)
  boxes := items149
  cover := by rw [allWeights63,itemBoxes149]; exact covers63
  checked := checkedItems149
def mode150 : CheckedMode (⟨63,⟨3,4,0,9⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds63
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough63 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive63 seed hs) w hw)
  boxes := items150
  cover := by rw [allWeights63,itemBoxes150]; exact covers63
  checked := checkedItems150
def mode151 : CheckedMode (⟨63,⟨4,0,5,7⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds63
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough63 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive63 seed hs) w hw)
  boxes := items151
  cover := by rw [allWeights63,itemBoxes151]; exact covers63
  checked := checkedItems151
def mode152 : CheckedMode (⟨63,⟨4,1,3,8⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds63
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough63 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive63 seed hs) w hw)
  boxes := items152
  cover := by rw [allWeights63,itemBoxes152]; exact covers63
  checked := checkedItems152
def mode153 : CheckedMode (⟨63,⟨4,2,1,9⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds63
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough63 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive63 seed hs) w hw)
  boxes := items153
  cover := by rw [allWeights63,itemBoxes153]; exact covers63
  checked := checkedItems153
def mode154 : CheckedMode (⟨63,⟨5,0,2,9⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds63
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough63 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive63 seed hs) w hw)
  boxes := items154
  cover := by rw [allWeights63,itemBoxes154]; exact covers63
  checked := checkedItems154
def mode155 : CheckedMode (⟨63,⟨5,1,0,10⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds63
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough63 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive63 seed hs) w hw)
  boxes := items155
  cover := by rw [allWeights63,itemBoxes155]; exact covers63
  checked := checkedItems155
def mode156 : CheckedMode (⟨64,⟨1,0,15,0⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds64
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough64 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive64 seed hs) w hw)
  boxes := items156
  cover := by rw [allWeights64,itemBoxes156]; exact covers64
  checked := checkedItems156
def mode157 : CheckedMode (⟨64,⟨1,1,13,1⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds64
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough64 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive64 seed hs) w hw)
  boxes := items157
  cover := by rw [allWeights64,itemBoxes157]; exact covers64
  checked := checkedItems157
def mode158 : CheckedMode (⟨64,⟨1,2,11,2⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds64
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough64 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive64 seed hs) w hw)
  boxes := items158
  cover := by rw [allWeights64,itemBoxes158]; exact covers64
  checked := checkedItems158
def mode159 : CheckedMode (⟨64,⟨1,3,9,3⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds64
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough64 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive64 seed hs) w hw)
  boxes := items159
  cover := by rw [allWeights64,itemBoxes159]; exact covers64
  checked := checkedItems159
def mode160 : CheckedMode (⟨64,⟨1,4,7,4⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds64
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough64 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive64 seed hs) w hw)
  boxes := items160
  cover := by rw [allWeights64,itemBoxes160]; exact covers64
  checked := checkedItems160
def mode161 : CheckedMode (⟨64,⟨1,5,5,5⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds64
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough64 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive64 seed hs) w hw)
  boxes := items161
  cover := by rw [allWeights64,itemBoxes161]; exact covers64
  checked := checkedItems161
def mode162 : CheckedMode (⟨64,⟨1,6,3,6⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds64
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough64 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive64 seed hs) w hw)
  boxes := items162
  cover := by rw [allWeights64,itemBoxes162]; exact covers64
  checked := checkedItems162
def mode163 : CheckedMode (⟨64,⟨1,7,1,7⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds64
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough64 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive64 seed hs) w hw)
  boxes := items163
  cover := by rw [allWeights64,itemBoxes163]; exact covers64
  checked := checkedItems163
def mode164 : CheckedMode (⟨64,⟨2,0,12,2⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds64
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough64 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive64 seed hs) w hw)
  boxes := items164
  cover := by rw [allWeights64,itemBoxes164]; exact covers64
  checked := checkedItems164
def mode165 : CheckedMode (⟨64,⟨2,1,10,3⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds64
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough64 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive64 seed hs) w hw)
  boxes := items165
  cover := by rw [allWeights64,itemBoxes165]; exact covers64
  checked := checkedItems165
def mode166 : CheckedMode (⟨64,⟨2,2,8,4⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds64
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough64 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive64 seed hs) w hw)
  boxes := items166
  cover := by rw [allWeights64,itemBoxes166]; exact covers64
  checked := checkedItems166
def mode167 : CheckedMode (⟨64,⟨2,3,6,5⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds64
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough64 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive64 seed hs) w hw)
  boxes := items167
  cover := by rw [allWeights64,itemBoxes167]; exact covers64
  checked := checkedItems167
def mode168 : CheckedMode (⟨64,⟨2,4,4,6⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds64
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough64 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive64 seed hs) w hw)
  boxes := items168
  cover := by rw [allWeights64,itemBoxes168]; exact covers64
  checked := checkedItems168
def mode169 : CheckedMode (⟨64,⟨2,5,2,7⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds64
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough64 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive64 seed hs) w hw)
  boxes := items169
  cover := by rw [allWeights64,itemBoxes169]; exact covers64
  checked := checkedItems169
def mode170 : CheckedMode (⟨64,⟨2,6,0,8⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds64
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough64 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive64 seed hs) w hw)
  boxes := items170
  cover := by rw [allWeights64,itemBoxes170]; exact covers64
  checked := checkedItems170
def mode171 : CheckedMode (⟨64,⟨3,0,9,4⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds64
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough64 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive64 seed hs) w hw)
  boxes := items171
  cover := by rw [allWeights64,itemBoxes171]; exact covers64
  checked := checkedItems171
def mode172 : CheckedMode (⟨64,⟨3,1,7,5⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds64
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough64 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive64 seed hs) w hw)
  boxes := items172
  cover := by rw [allWeights64,itemBoxes172]; exact covers64
  checked := checkedItems172
def mode173 : CheckedMode (⟨64,⟨3,2,5,6⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds64
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough64 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive64 seed hs) w hw)
  boxes := items173
  cover := by rw [allWeights64,itemBoxes173]; exact covers64
  checked := checkedItems173
def mode174 : CheckedMode (⟨64,⟨3,3,3,7⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds64
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough64 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive64 seed hs) w hw)
  boxes := items174
  cover := by rw [allWeights64,itemBoxes174]; exact covers64
  checked := checkedItems174
def mode175 : CheckedMode (⟨64,⟨3,4,1,8⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds64
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough64 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive64 seed hs) w hw)
  boxes := items175
  cover := by rw [allWeights64,itemBoxes175]; exact covers64
  checked := checkedItems175
def mode176 : CheckedMode (⟨64,⟨4,0,6,6⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds64
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough64 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive64 seed hs) w hw)
  boxes := items176
  cover := by rw [allWeights64,itemBoxes176]; exact covers64
  checked := checkedItems176
def mode177 : CheckedMode (⟨64,⟨4,1,4,7⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds64
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough64 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive64 seed hs) w hw)
  boxes := items177
  cover := by rw [allWeights64,itemBoxes177]; exact covers64
  checked := checkedItems177
def mode178 : CheckedMode (⟨64,⟨4,2,2,8⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds64
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough64 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive64 seed hs) w hw)
  boxes := items178
  cover := by rw [allWeights64,itemBoxes178]; exact covers64
  checked := checkedItems178
def mode179 : CheckedMode (⟨64,⟨4,3,0,9⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds64
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough64 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive64 seed hs) w hw)
  boxes := items179
  cover := by rw [allWeights64,itemBoxes179]; exact covers64
  checked := checkedItems179
def mode180 : CheckedMode (⟨64,⟨5,0,3,8⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds64
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough64 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive64 seed hs) w hw)
  boxes := items180
  cover := by rw [allWeights64,itemBoxes180]; exact covers64
  checked := checkedItems180
def mode181 : CheckedMode (⟨64,⟨5,1,1,9⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds64
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough64 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive64 seed hs) w hw)
  boxes := items181
  cover := by rw [allWeights64,itemBoxes181]; exact covers64
  checked := checkedItems181
def mode182 : CheckedMode (⟨64,⟨6,0,0,10⟩⟩ : Mode) where
  massLower := by decide
  massUpper := by decide
  seeds := graphSeeds64
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough64 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive64 seed hs) w hw)
  boxes := items182
  cover := by rw [allWeights64,itemBoxes182]; exact covers64
  checked := checkedItems182
def checkedModes : List (Σ mode : Mode, CheckedMode mode) := [⟨(⟨56,⟨0,0,10,6⟩⟩ : Mode),mode0⟩,⟨(⟨56,⟨0,1,8,7⟩⟩ : Mode),mode1⟩,⟨(⟨56,⟨1,0,7,8⟩⟩ : Mode),mode2⟩,⟨(⟨56,⟨1,1,5,9⟩⟩ : Mode),mode3⟩,⟨(⟨57,⟨0,0,11,5⟩⟩ : Mode),mode4⟩,⟨(⟨57,⟨0,1,9,6⟩⟩ : Mode),mode5⟩,⟨(⟨57,⟨0,2,7,7⟩⟩ : Mode),mode6⟩,⟨(⟨57,⟨0,3,5,8⟩⟩ : Mode),mode7⟩,⟨(⟨57,⟨0,4,3,9⟩⟩ : Mode),mode8⟩,⟨(⟨57,⟨0,5,1,10⟩⟩ : Mode),mode9⟩,⟨(⟨57,⟨1,0,8,7⟩⟩ : Mode),mode10⟩,⟨(⟨57,⟨1,1,6,8⟩⟩ : Mode),mode11⟩,⟨(⟨57,⟨1,2,4,9⟩⟩ : Mode),mode12⟩,⟨(⟨57,⟨1,3,2,10⟩⟩ : Mode),mode13⟩,⟨(⟨57,⟨1,4,0,11⟩⟩ : Mode),mode14⟩,⟨(⟨57,⟨2,0,5,9⟩⟩ : Mode),mode15⟩,⟨(⟨57,⟨2,1,3,10⟩⟩ : Mode),mode16⟩,⟨(⟨57,⟨2,2,1,11⟩⟩ : Mode),mode17⟩,⟨(⟨57,⟨3,0,2,11⟩⟩ : Mode),mode18⟩,⟨(⟨57,⟨3,1,0,12⟩⟩ : Mode),mode19⟩,⟨(⟨58,⟨0,0,12,4⟩⟩ : Mode),mode20⟩,⟨(⟨58,⟨0,1,10,5⟩⟩ : Mode),mode21⟩,⟨(⟨58,⟨0,2,8,6⟩⟩ : Mode),mode22⟩,⟨(⟨58,⟨0,3,6,7⟩⟩ : Mode),mode23⟩,⟨(⟨58,⟨0,4,4,8⟩⟩ : Mode),mode24⟩,⟨(⟨58,⟨0,5,2,9⟩⟩ : Mode),mode25⟩,⟨(⟨58,⟨0,6,0,10⟩⟩ : Mode),mode26⟩,⟨(⟨58,⟨1,0,9,6⟩⟩ : Mode),mode27⟩,⟨(⟨58,⟨1,1,7,7⟩⟩ : Mode),mode28⟩,⟨(⟨58,⟨1,2,5,8⟩⟩ : Mode),mode29⟩,⟨(⟨58,⟨1,3,3,9⟩⟩ : Mode),mode30⟩,⟨(⟨58,⟨1,4,1,10⟩⟩ : Mode),mode31⟩,⟨(⟨58,⟨2,0,6,8⟩⟩ : Mode),mode32⟩,⟨(⟨58,⟨2,1,4,9⟩⟩ : Mode),mode33⟩,⟨(⟨58,⟨2,2,2,10⟩⟩ : Mode),mode34⟩,⟨(⟨58,⟨2,3,0,11⟩⟩ : Mode),mode35⟩,⟨(⟨58,⟨3,0,3,10⟩⟩ : Mode),mode36⟩,⟨(⟨58,⟨3,1,1,11⟩⟩ : Mode),mode37⟩,⟨(⟨58,⟨4,0,0,12⟩⟩ : Mode),mode38⟩,⟨(⟨59,⟨0,0,13,3⟩⟩ : Mode),mode39⟩,⟨(⟨59,⟨0,1,11,4⟩⟩ : Mode),mode40⟩,⟨(⟨59,⟨0,2,9,5⟩⟩ : Mode),mode41⟩,⟨(⟨59,⟨0,3,7,6⟩⟩ : Mode),mode42⟩,⟨(⟨59,⟨0,4,5,7⟩⟩ : Mode),mode43⟩,⟨(⟨59,⟨0,5,3,8⟩⟩ : Mode),mode44⟩,⟨(⟨59,⟨0,6,1,9⟩⟩ : Mode),mode45⟩,⟨(⟨59,⟨1,0,10,5⟩⟩ : Mode),mode46⟩,⟨(⟨59,⟨1,1,8,6⟩⟩ : Mode),mode47⟩,⟨(⟨59,⟨1,2,6,7⟩⟩ : Mode),mode48⟩,⟨(⟨59,⟨1,3,4,8⟩⟩ : Mode),mode49⟩,⟨(⟨59,⟨1,4,2,9⟩⟩ : Mode),mode50⟩,⟨(⟨59,⟨1,5,0,10⟩⟩ : Mode),mode51⟩,⟨(⟨59,⟨2,0,7,7⟩⟩ : Mode),mode52⟩,⟨(⟨59,⟨2,1,5,8⟩⟩ : Mode),mode53⟩,⟨(⟨59,⟨2,2,3,9⟩⟩ : Mode),mode54⟩,⟨(⟨59,⟨2,3,1,10⟩⟩ : Mode),mode55⟩,⟨(⟨59,⟨3,0,4,9⟩⟩ : Mode),mode56⟩,⟨(⟨59,⟨3,1,2,10⟩⟩ : Mode),mode57⟩,⟨(⟨59,⟨3,2,0,11⟩⟩ : Mode),mode58⟩,⟨(⟨59,⟨4,0,1,11⟩⟩ : Mode),mode59⟩,⟨(⟨60,⟨0,0,14,2⟩⟩ : Mode),mode60⟩,⟨(⟨60,⟨0,1,12,3⟩⟩ : Mode),mode61⟩,⟨(⟨60,⟨0,2,10,4⟩⟩ : Mode),mode62⟩,⟨(⟨60,⟨0,3,8,5⟩⟩ : Mode),mode63⟩,⟨(⟨60,⟨0,4,6,6⟩⟩ : Mode),mode64⟩,⟨(⟨60,⟨0,5,4,7⟩⟩ : Mode),mode65⟩,⟨(⟨60,⟨0,6,2,8⟩⟩ : Mode),mode66⟩,⟨(⟨60,⟨0,7,0,9⟩⟩ : Mode),mode67⟩,⟨(⟨60,⟨1,0,11,4⟩⟩ : Mode),mode68⟩,⟨(⟨60,⟨1,1,9,5⟩⟩ : Mode),mode69⟩,⟨(⟨60,⟨1,2,7,6⟩⟩ : Mode),mode70⟩,⟨(⟨60,⟨1,3,5,7⟩⟩ : Mode),mode71⟩,⟨(⟨60,⟨1,4,3,8⟩⟩ : Mode),mode72⟩,⟨(⟨60,⟨1,5,1,9⟩⟩ : Mode),mode73⟩,⟨(⟨60,⟨2,0,8,6⟩⟩ : Mode),mode74⟩,⟨(⟨60,⟨2,1,6,7⟩⟩ : Mode),mode75⟩,⟨(⟨60,⟨2,2,4,8⟩⟩ : Mode),mode76⟩,⟨(⟨60,⟨2,3,2,9⟩⟩ : Mode),mode77⟩,⟨(⟨60,⟨2,4,0,10⟩⟩ : Mode),mode78⟩,⟨(⟨60,⟨3,0,5,8⟩⟩ : Mode),mode79⟩,⟨(⟨60,⟨3,1,3,9⟩⟩ : Mode),mode80⟩,⟨(⟨60,⟨3,2,1,10⟩⟩ : Mode),mode81⟩,⟨(⟨60,⟨4,0,2,10⟩⟩ : Mode),mode82⟩,⟨(⟨60,⟨4,1,0,11⟩⟩ : Mode),mode83⟩,⟨(⟨61,⟨0,0,15,1⟩⟩ : Mode),mode84⟩,⟨(⟨61,⟨0,1,13,2⟩⟩ : Mode),mode85⟩,⟨(⟨61,⟨0,2,11,3⟩⟩ : Mode),mode86⟩,⟨(⟨61,⟨0,3,9,4⟩⟩ : Mode),mode87⟩,⟨(⟨61,⟨0,4,7,5⟩⟩ : Mode),mode88⟩,⟨(⟨61,⟨0,5,5,6⟩⟩ : Mode),mode89⟩,⟨(⟨61,⟨0,6,3,7⟩⟩ : Mode),mode90⟩,⟨(⟨61,⟨0,7,1,8⟩⟩ : Mode),mode91⟩,⟨(⟨61,⟨1,0,12,3⟩⟩ : Mode),mode92⟩,⟨(⟨61,⟨1,1,10,4⟩⟩ : Mode),mode93⟩,⟨(⟨61,⟨1,2,8,5⟩⟩ : Mode),mode94⟩,⟨(⟨61,⟨1,3,6,6⟩⟩ : Mode),mode95⟩,⟨(⟨61,⟨1,4,4,7⟩⟩ : Mode),mode96⟩,⟨(⟨61,⟨1,5,2,8⟩⟩ : Mode),mode97⟩,⟨(⟨61,⟨1,6,0,9⟩⟩ : Mode),mode98⟩,⟨(⟨61,⟨2,0,9,5⟩⟩ : Mode),mode99⟩,⟨(⟨61,⟨2,1,7,6⟩⟩ : Mode),mode100⟩,⟨(⟨61,⟨2,2,5,7⟩⟩ : Mode),mode101⟩,⟨(⟨61,⟨2,3,3,8⟩⟩ : Mode),mode102⟩,⟨(⟨61,⟨2,4,1,9⟩⟩ : Mode),mode103⟩,⟨(⟨61,⟨3,0,6,7⟩⟩ : Mode),mode104⟩,⟨(⟨61,⟨3,1,4,8⟩⟩ : Mode),mode105⟩,⟨(⟨61,⟨3,2,2,9⟩⟩ : Mode),mode106⟩,⟨(⟨61,⟨3,3,0,10⟩⟩ : Mode),mode107⟩,⟨(⟨61,⟨4,0,3,9⟩⟩ : Mode),mode108⟩,⟨(⟨61,⟨4,1,1,10⟩⟩ : Mode),mode109⟩,⟨(⟨61,⟨5,0,0,11⟩⟩ : Mode),mode110⟩,⟨(⟨62,⟨1,0,13,2⟩⟩ : Mode),mode111⟩,⟨(⟨62,⟨1,1,11,3⟩⟩ : Mode),mode112⟩,⟨(⟨62,⟨1,2,9,4⟩⟩ : Mode),mode113⟩,⟨(⟨62,⟨1,3,7,5⟩⟩ : Mode),mode114⟩,⟨(⟨62,⟨1,4,5,6⟩⟩ : Mode),mode115⟩,⟨(⟨62,⟨1,5,3,7⟩⟩ : Mode),mode116⟩,⟨(⟨62,⟨1,6,1,8⟩⟩ : Mode),mode117⟩,⟨(⟨62,⟨2,0,10,4⟩⟩ : Mode),mode118⟩,⟨(⟨62,⟨2,1,8,5⟩⟩ : Mode),mode119⟩,⟨(⟨62,⟨2,2,6,6⟩⟩ : Mode),mode120⟩,⟨(⟨62,⟨2,3,4,7⟩⟩ : Mode),mode121⟩,⟨(⟨62,⟨2,4,2,8⟩⟩ : Mode),mode122⟩,⟨(⟨62,⟨2,5,0,9⟩⟩ : Mode),mode123⟩,⟨(⟨62,⟨3,0,7,6⟩⟩ : Mode),mode124⟩,⟨(⟨62,⟨3,1,5,7⟩⟩ : Mode),mode125⟩,⟨(⟨62,⟨3,2,3,8⟩⟩ : Mode),mode126⟩,⟨(⟨62,⟨3,3,1,9⟩⟩ : Mode),mode127⟩,⟨(⟨62,⟨4,0,4,8⟩⟩ : Mode),mode128⟩,⟨(⟨62,⟨4,1,2,9⟩⟩ : Mode),mode129⟩,⟨(⟨62,⟨4,2,0,10⟩⟩ : Mode),mode130⟩,⟨(⟨62,⟨5,0,1,10⟩⟩ : Mode),mode131⟩,⟨(⟨63,⟨1,0,14,1⟩⟩ : Mode),mode132⟩,⟨(⟨63,⟨1,1,12,2⟩⟩ : Mode),mode133⟩,⟨(⟨63,⟨1,2,10,3⟩⟩ : Mode),mode134⟩,⟨(⟨63,⟨1,3,8,4⟩⟩ : Mode),mode135⟩,⟨(⟨63,⟨1,4,6,5⟩⟩ : Mode),mode136⟩,⟨(⟨63,⟨1,5,4,6⟩⟩ : Mode),mode137⟩,⟨(⟨63,⟨1,6,2,7⟩⟩ : Mode),mode138⟩,⟨(⟨63,⟨1,7,0,8⟩⟩ : Mode),mode139⟩,⟨(⟨63,⟨2,0,11,3⟩⟩ : Mode),mode140⟩,⟨(⟨63,⟨2,1,9,4⟩⟩ : Mode),mode141⟩,⟨(⟨63,⟨2,2,7,5⟩⟩ : Mode),mode142⟩,⟨(⟨63,⟨2,3,5,6⟩⟩ : Mode),mode143⟩,⟨(⟨63,⟨2,4,3,7⟩⟩ : Mode),mode144⟩,⟨(⟨63,⟨2,5,1,8⟩⟩ : Mode),mode145⟩,⟨(⟨63,⟨3,0,8,5⟩⟩ : Mode),mode146⟩,⟨(⟨63,⟨3,1,6,6⟩⟩ : Mode),mode147⟩,⟨(⟨63,⟨3,2,4,7⟩⟩ : Mode),mode148⟩,⟨(⟨63,⟨3,3,2,8⟩⟩ : Mode),mode149⟩,⟨(⟨63,⟨3,4,0,9⟩⟩ : Mode),mode150⟩,⟨(⟨63,⟨4,0,5,7⟩⟩ : Mode),mode151⟩,⟨(⟨63,⟨4,1,3,8⟩⟩ : Mode),mode152⟩,⟨(⟨63,⟨4,2,1,9⟩⟩ : Mode),mode153⟩,⟨(⟨63,⟨5,0,2,9⟩⟩ : Mode),mode154⟩,⟨(⟨63,⟨5,1,0,10⟩⟩ : Mode),mode155⟩,⟨(⟨64,⟨1,0,15,0⟩⟩ : Mode),mode156⟩,⟨(⟨64,⟨1,1,13,1⟩⟩ : Mode),mode157⟩,⟨(⟨64,⟨1,2,11,2⟩⟩ : Mode),mode158⟩,⟨(⟨64,⟨1,3,9,3⟩⟩ : Mode),mode159⟩,⟨(⟨64,⟨1,4,7,4⟩⟩ : Mode),mode160⟩,⟨(⟨64,⟨1,5,5,5⟩⟩ : Mode),mode161⟩,⟨(⟨64,⟨1,6,3,6⟩⟩ : Mode),mode162⟩,⟨(⟨64,⟨1,7,1,7⟩⟩ : Mode),mode163⟩,⟨(⟨64,⟨2,0,12,2⟩⟩ : Mode),mode164⟩,⟨(⟨64,⟨2,1,10,3⟩⟩ : Mode),mode165⟩,⟨(⟨64,⟨2,2,8,4⟩⟩ : Mode),mode166⟩,⟨(⟨64,⟨2,3,6,5⟩⟩ : Mode),mode167⟩,⟨(⟨64,⟨2,4,4,6⟩⟩ : Mode),mode168⟩,⟨(⟨64,⟨2,5,2,7⟩⟩ : Mode),mode169⟩,⟨(⟨64,⟨2,6,0,8⟩⟩ : Mode),mode170⟩,⟨(⟨64,⟨3,0,9,4⟩⟩ : Mode),mode171⟩,⟨(⟨64,⟨3,1,7,5⟩⟩ : Mode),mode172⟩,⟨(⟨64,⟨3,2,5,6⟩⟩ : Mode),mode173⟩,⟨(⟨64,⟨3,3,3,7⟩⟩ : Mode),mode174⟩,⟨(⟨64,⟨3,4,1,8⟩⟩ : Mode),mode175⟩,⟨(⟨64,⟨4,0,6,6⟩⟩ : Mode),mode176⟩,⟨(⟨64,⟨4,1,4,7⟩⟩ : Mode),mode177⟩,⟨(⟨64,⟨4,2,2,8⟩⟩ : Mode),mode178⟩,⟨(⟨64,⟨4,3,0,9⟩⟩ : Mode),mode179⟩,⟨(⟨64,⟨5,0,3,8⟩⟩ : Mode),mode180⟩,⟨(⟨64,⟨5,1,1,9⟩⟩ : Mode),mode181⟩,⟨(⟨64,⟨6,0,0,10⟩⟩ : Mode),mode182⟩]
theorem checkedKeys : checkedModes.map Sigma.fst = keys := rfl
theorem covered (mode : Mode) (hm : mode ∈ keys) : Nonempty (CheckedMode mode) := by
  rw [← checkedKeys] at hm
  obtain ⟨⟨key,cert⟩,_,eq⟩ := List.mem_map.mp hm
  exact ⟨eq ▸ cert⟩
theorem minimum_five_maximum_eight_impossible_91 (G : SimpleGraph V)
    (tf : G.CliqueFree 3) (m : G.edgeFinset.card = 91) (bad : ∀ c, 52 ≤ loss G c univ)
    (minimum : ∀ a, 5 ≤ G.degree a) (maximum : ∀ a, G.degree a ≤ 8)
    (saturated : ∀ a b, a ≠ b → ¬ G.Adj a b → ∃ y, G.Adj a y ∧ G.Adj b y)
    (hasFive : ∃ a, G.degree a = 5) : False := by
  obtain ⟨v,dv,minimumFive,maximumFive,mode⟩ := select_mode G m bad minimum maximum hasFive
  obtain ⟨checked⟩ := covered _ (mem_keys _ minimumFive maximumFive _ mode)
  exact CheckedMode.eliminates G tf m bad minimum maximum saturated v dv checked
end Erdos23SwitchSat.MinFive
#print axioms Erdos23SwitchSat.MinFive.minimum_five_maximum_eight_impossible_91
