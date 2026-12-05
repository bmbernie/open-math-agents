import WeightedSwitchUniformEliminate
import WeightedSwitchUniformPackedSeeds
import WeightedSwitchAnalytic
import WeightedSwitchMinFiveSmallSeeds
import WeightedSwitchNineSmallSeeds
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
import WeightedSwitchNineSeed00
import WeightedSwitchNineSeed02
import WeightedSwitchNineSeed03
import WeightedSwitchNineSeed05
import WeightedSwitchNineSeed06
import WeightedSwitchNineSeed07
import WeightedSwitchUniformDuals00
import WeightedSwitchUniformDuals01
import WeightedSwitchUniformDuals02
import WeightedSwitchUniformDuals03
import WeightedSwitchUniformDuals04
import WeightedSwitchUniformDuals05
namespace Erdos23SwitchSat.Uniform
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Finset SimpleGraph N5Reduction
open scoped Classical
def graphSeeds57 : List GraphSeed := [WeakH56Min00.seed,WeakH57Min03.seed,twoFourSeed,WeakH57Min00.seed,WeakH56Min12.seed,oneThreeSeed,WeakH56Min02.seed,WeakH56Min09.seed,WeakH57Min13.seed,WeakH56Min07.seed,WeakH56Min11.seed,WeakH56Min01.seed,WeakH57Min06.seed,WeakH56Min15.seed,WeakH57Min05.seed,WeakH56Min16.seed,WeakH56Min04.seed,WeakH57Min04.seed,H56Seed05.seed,WeakH57Min07.seed,WeakH56Min13.seed,WeakH57Min08.seed,H57Seed13.seed,H56Seed42.seed,H56Seed45.seed,H56Seed40.seed,H56Seed54.seed,H56Seed39.seed,ExtraMinH56Seed00.seed,ExtraMinH56Seed01.seed,ExtraMinH56Seed02.seed,ExtraMinH57Seed03.seed,ExtraMinH57Seed04.seed,ExtraMinH57Seed05.seed,Min5ReducedH57Seed00.seed,Min5ReducedH57Seed01.seed,NineReducedH57Seed02.seed,NineReducedH57Seed03.seed,NineReducedH57Seed04.seed,NineReducedH57Seed11.seed,D9ClippedH57Seed00.seed,D9ClippedH57Seed03.seed,D9ClippedH57Seed04.seed,D9ClippedH57Seed07.seed,D9ClippedH57Seed10.seed,D9ClippedH57Seed30.seed,D9ClippedH57Seed35.seed,D9ClippedH57Seed38.seed,UniformD9FiveH57Seed00.seed,UniformD9FiveH57Seed03.seed,UniformD9FiveH57Seed12.seed,UniformD9FiveH57Seed17.seed,UniformD9FiveH57Seed20.seed,UniformD9FiveH57Seed22.seed,UniformD9FiveH57Seed32.seed,UniformD9FiveH57Seed36.seed,UniformD9FiveH57Seed40.seed,UniformD91AllH57Seed00.seed,UniformD91AllH57Seed04.seed,UniformD91AllH57Seed06.seed,UniformD91AllH57Seed07.seed,UniformD91AllH57Seed09.seed,UniformD91AllH57Seed10.seed,UniformD91AllH57Seed11.seed,UniformD91AllH57Seed14.seed,UniformD91AllH57Seed18.seed]
theorem allWeights57 : graphSeeds57.map GraphSeed.weights = seedWeights57 := rfl
theorem allEnough57 : graphSeeds57.all (fun seed => decide (66-57 ≤ seed.target)) = true := by decide +kernel
theorem allPositive57 : graphSeeds57.all (fun seed => seed.weights.all (fun w => decide (1 ≤ w))) = true := by decide +kernel
def graphSeeds58 : List GraphSeed := [WeakH56Min00.seed,WeakH57Min03.seed,twoFourSeed,WeakH57Min00.seed,ramseyEightSeed,WeakH58Min03.seed,WeakH56Min12.seed,WeakH58Min04.seed,oneThreeSeed,WeakH56Min02.seed,WeakH58Min01.seed,WeakH56Min09.seed,WeakH57Min13.seed,WeakH56Min07.seed,WeakH56Min11.seed,WeakH58Min06.seed,WeakH56Min01.seed,WeakH58Min02.seed,WeakH57Min06.seed,WeakH58Min00.seed,WeakH56Min15.seed,WeakH57Min05.seed,WeakH56Min16.seed,WeakH56Min04.seed,WeakH57Min04.seed,WeakH58Min05.seed,H56Seed05.seed,WeakH57Min07.seed,WeakH56Min13.seed,WeakH57Min08.seed,H57Seed13.seed,H56Seed42.seed,H56Seed45.seed,H56Seed40.seed,H56Seed54.seed,H56Seed39.seed,ExtraMinH56Seed00.seed,ExtraMinH56Seed01.seed,ExtraMinH56Seed02.seed,ExtraMinH57Seed03.seed,ExtraMinH57Seed04.seed,ExtraMinH57Seed05.seed,ExtraMinH58Seed06.seed,Min5ReducedH57Seed00.seed,Min5ReducedH57Seed01.seed,Min5ReducedH58Seed02.seed,Min5ReducedH58Seed03.seed,Min5ReducedH58Seed04.seed,NineReducedH57Seed02.seed,NineReducedH57Seed03.seed,NineReducedH57Seed04.seed,NineReducedH57Seed11.seed,NineReducedH58Seed12.seed,D9ClippedH57Seed00.seed,D9ClippedH57Seed03.seed,D9ClippedH57Seed04.seed,D9ClippedH57Seed07.seed,D9ClippedH57Seed10.seed,D9ClippedH57Seed30.seed,D9ClippedH57Seed35.seed,D9ClippedH57Seed38.seed,UniformD9FiveH57Seed00.seed,UniformD9FiveH57Seed03.seed,UniformD9FiveH57Seed12.seed,UniformD9FiveH57Seed17.seed,UniformD9FiveH57Seed20.seed,UniformD9FiveH57Seed22.seed,UniformD9FiveH57Seed32.seed,UniformD9FiveH57Seed36.seed,UniformD9FiveH57Seed40.seed,UniformD9FiveH58Seed00.seed,UniformD9FiveH58Seed07.seed,UniformD9FiveH58Seed08.seed,UniformD91AllH57Seed00.seed,UniformD91AllH57Seed04.seed,UniformD91AllH57Seed06.seed,UniformD91AllH57Seed07.seed,UniformD91AllH57Seed09.seed,UniformD91AllH57Seed10.seed,UniformD91AllH57Seed11.seed,UniformD91AllH57Seed14.seed,UniformD91AllH57Seed18.seed,UniformD91AllH58Seed01.seed,UniformD91AllH58Seed02.seed,UniformD91AllH58Seed04.seed,UniformD91AllH58Seed05.seed,UniformD91AllH58Seed06.seed,UniformD91AllH58Seed08.seed]
theorem allWeights58 : graphSeeds58.map GraphSeed.weights = seedWeights58 := rfl
theorem allEnough58 : graphSeeds58.all (fun seed => decide (66-58 ≤ seed.target)) = true := by decide +kernel
theorem allPositive58 : graphSeeds58.all (fun seed => seed.weights.all (fun w => decide (1 ≤ w))) = true := by decide +kernel
def graphSeeds59 : List GraphSeed := [WeakH56Min00.seed,WeakH57Min03.seed,twoFourSeed,WeakH57Min00.seed,ramseyEightSeed,WeakH58Min03.seed,WeakH56Min12.seed,WeakH59Min00.seed,WeakH58Min04.seed,oneThreeSeed,WeakH56Min02.seed,WeakH58Min01.seed,WeakH56Min09.seed,WeakH57Min13.seed,WeakH56Min07.seed,WeakH56Min11.seed,WeakH58Min06.seed,WeakH56Min01.seed,WeakH58Min02.seed,WeakH57Min06.seed,WeakH58Min00.seed,WeakH56Min15.seed,WeakH59Min01.seed,ramseySevenSeed,WeakH57Min05.seed,WeakH56Min16.seed,WeakH56Min04.seed,WeakH57Min04.seed,WeakH58Min05.seed,H56Seed05.seed,WeakH57Min07.seed,WeakH56Min13.seed,WeakH59Min04.seed,WeakH57Min08.seed,H57Seed13.seed,H56Seed42.seed,H56Seed45.seed,H56Seed40.seed,H56Seed54.seed,H56Seed39.seed,ExtraMinH56Seed00.seed,ExtraMinH56Seed01.seed,ExtraMinH56Seed02.seed,ExtraMinH57Seed03.seed,ExtraMinH57Seed04.seed,ExtraMinH57Seed05.seed,ExtraMinH58Seed06.seed,ExtraMinH59Seed07.seed,Min5ReducedH57Seed00.seed,Min5ReducedH57Seed01.seed,Min5ReducedH58Seed02.seed,Min5ReducedH58Seed03.seed,Min5ReducedH58Seed04.seed,Min5ReducedH59Seed05.seed,Min5ReducedH59Seed06.seed,NineReducedH57Seed02.seed,NineReducedH57Seed03.seed,NineReducedH57Seed04.seed,NineReducedH57Seed11.seed,NineReducedH58Seed12.seed,D9ClippedH57Seed00.seed,D9ClippedH57Seed03.seed,D9ClippedH57Seed04.seed,D9ClippedH57Seed07.seed,D9ClippedH57Seed10.seed,D9ClippedH57Seed30.seed,D9ClippedH57Seed35.seed,D9ClippedH57Seed38.seed,D9ClippedH59Seed00.seed,UniformD9FiveH57Seed00.seed,UniformD9FiveH57Seed03.seed,UniformD9FiveH57Seed12.seed,UniformD9FiveH57Seed17.seed,UniformD9FiveH57Seed20.seed,UniformD9FiveH57Seed22.seed,UniformD9FiveH57Seed32.seed,UniformD9FiveH57Seed36.seed,UniformD9FiveH57Seed40.seed,UniformD9FiveH58Seed00.seed,UniformD9FiveH58Seed07.seed,UniformD9FiveH58Seed08.seed,UniformD9FiveH59Seed00.seed,UniformD9FiveH59Seed07.seed,UniformD91AllH57Seed00.seed,UniformD91AllH57Seed04.seed,UniformD91AllH57Seed06.seed,UniformD91AllH57Seed07.seed,UniformD91AllH57Seed09.seed,UniformD91AllH57Seed10.seed,UniformD91AllH57Seed11.seed,UniformD91AllH57Seed14.seed,UniformD91AllH57Seed18.seed,UniformD91AllH58Seed01.seed,UniformD91AllH58Seed02.seed,UniformD91AllH58Seed04.seed,UniformD91AllH58Seed05.seed,UniformD91AllH58Seed06.seed,UniformD91AllH58Seed08.seed,UniformD91AllH59Seed01.seed,UniformD91AllH59Seed03.seed]
theorem allWeights59 : graphSeeds59.map GraphSeed.weights = seedWeights59 := rfl
theorem allEnough59 : graphSeeds59.all (fun seed => decide (66-59 ≤ seed.target)) = true := by decide +kernel
theorem allPositive59 : graphSeeds59.all (fun seed => seed.weights.all (fun w => decide (1 ≤ w))) = true := by decide +kernel
def graphSeeds60 : List GraphSeed := [WeakH56Min00.seed,WeakH57Min03.seed,twoFourSeed,WeakH57Min00.seed,ramseyEightSeed,WeakH58Min03.seed,WeakH56Min12.seed,WeakH59Min00.seed,WeakH58Min04.seed,oneThreeSeed,WeakH56Min02.seed,WeakH58Min01.seed,WeakH56Min09.seed,WeakH57Min13.seed,WeakH56Min07.seed,WeakH56Min11.seed,WeakH58Min06.seed,WeakH56Min01.seed,WeakH58Min02.seed,WeakH57Min06.seed,WeakH58Min00.seed,WeakH56Min15.seed,WeakH59Min01.seed,ramseySevenSeed,WeakH57Min05.seed,WeakH56Min16.seed,WeakH56Min04.seed,WeakH57Min04.seed,WeakH58Min05.seed,H56Seed05.seed,WeakH57Min07.seed,WeakH56Min13.seed,WeakH59Min04.seed,WeakH57Min08.seed,H57Seed13.seed,H56Seed42.seed,H56Seed45.seed,H56Seed40.seed,H56Seed54.seed,H56Seed39.seed,ExtraMinH56Seed00.seed,ExtraMinH56Seed01.seed,ExtraMinH56Seed02.seed,ExtraMinH57Seed03.seed,ExtraMinH57Seed04.seed,ExtraMinH57Seed05.seed,ExtraMinH58Seed06.seed,ExtraMinH59Seed07.seed,Min5ReducedH57Seed00.seed,Min5ReducedH57Seed01.seed,Min5ReducedH58Seed02.seed,Min5ReducedH58Seed03.seed,Min5ReducedH58Seed04.seed,Min5ReducedH59Seed05.seed,Min5ReducedH59Seed06.seed,Min5ReducedH60Seed07.seed,Min5ReducedH60Seed08.seed,Min5ReducedH60Seed09.seed,NineReducedH57Seed02.seed,NineReducedH57Seed03.seed,NineReducedH57Seed04.seed,NineReducedH57Seed11.seed,NineReducedH58Seed12.seed,D9ClippedH57Seed00.seed,D9ClippedH57Seed03.seed,D9ClippedH57Seed04.seed,D9ClippedH57Seed07.seed,D9ClippedH57Seed10.seed,D9ClippedH57Seed30.seed,D9ClippedH57Seed35.seed,D9ClippedH57Seed38.seed,D9ClippedH59Seed00.seed,UniformD9FiveH57Seed00.seed,UniformD9FiveH57Seed03.seed,UniformD9FiveH57Seed12.seed,UniformD9FiveH57Seed17.seed,UniformD9FiveH57Seed20.seed,UniformD9FiveH57Seed22.seed,UniformD9FiveH57Seed32.seed,UniformD9FiveH57Seed36.seed,UniformD9FiveH57Seed40.seed,UniformD9FiveH58Seed00.seed,UniformD9FiveH58Seed07.seed,UniformD9FiveH58Seed08.seed,UniformD9FiveH59Seed00.seed,UniformD9FiveH59Seed07.seed,UniformD9FiveH60Seed00.seed,UniformD91AllH57Seed00.seed,UniformD91AllH57Seed04.seed,UniformD91AllH57Seed06.seed,UniformD91AllH57Seed07.seed,UniformD91AllH57Seed09.seed,UniformD91AllH57Seed10.seed,UniformD91AllH57Seed11.seed,UniformD91AllH57Seed14.seed,UniformD91AllH57Seed18.seed,UniformD91AllH58Seed01.seed,UniformD91AllH58Seed02.seed,UniformD91AllH58Seed04.seed,UniformD91AllH58Seed05.seed,UniformD91AllH58Seed06.seed,UniformD91AllH58Seed08.seed,UniformD91AllH59Seed01.seed,UniformD91AllH59Seed03.seed,UniformD91AllH60Seed04.seed]
theorem allWeights60 : graphSeeds60.map GraphSeed.weights = seedWeights60 := rfl
theorem allEnough60 : graphSeeds60.all (fun seed => decide (66-60 ≤ seed.target)) = true := by decide +kernel
theorem allPositive60 : graphSeeds60.all (fun seed => seed.weights.all (fun w => decide (1 ≤ w))) = true := by decide +kernel
def graphSeeds61 : List GraphSeed := [WeakH56Min00.seed,WeakH57Min03.seed,twoFourSeed,WeakH57Min00.seed,ramseyEightSeed,WeakH58Min03.seed,WeakH56Min12.seed,WeakH59Min00.seed,WeakH58Min04.seed,oneThreeSeed,WeakH56Min02.seed,WeakH58Min01.seed,WeakH56Min09.seed,WeakH57Min13.seed,WeakH56Min07.seed,WeakH56Min11.seed,WeakH58Min06.seed,WeakH56Min01.seed,WeakH58Min02.seed,WeakH57Min06.seed,WeakH58Min00.seed,WeakH56Min15.seed,WeakH59Min01.seed,ramseySevenSeed,WeakH57Min05.seed,WeakH56Min16.seed,WeakH56Min04.seed,WeakH57Min04.seed,WeakH58Min05.seed,H56Seed05.seed,WeakH57Min07.seed,WeakH56Min13.seed,WeakH59Min04.seed,WeakH57Min08.seed,H57Seed13.seed,H56Seed42.seed,H56Seed45.seed,H56Seed40.seed,H56Seed54.seed,H56Seed39.seed,ExtraMinH56Seed00.seed,ExtraMinH56Seed01.seed,ExtraMinH56Seed02.seed,ExtraMinH57Seed03.seed,ExtraMinH57Seed04.seed,ExtraMinH57Seed05.seed,ExtraMinH58Seed06.seed,ExtraMinH59Seed07.seed,Min5ReducedH57Seed00.seed,Min5ReducedH57Seed01.seed,Min5ReducedH58Seed02.seed,Min5ReducedH58Seed03.seed,Min5ReducedH58Seed04.seed,Min5ReducedH59Seed05.seed,Min5ReducedH59Seed06.seed,Min5ReducedH60Seed07.seed,Min5ReducedH60Seed08.seed,Min5ReducedH60Seed09.seed,Min5ReducedH61Seed10.seed,Min5ReducedH61Seed11.seed,NineReducedH57Seed02.seed,NineReducedH57Seed03.seed,NineReducedH57Seed04.seed,NineReducedH57Seed11.seed,NineReducedH58Seed12.seed,D9ClippedH57Seed00.seed,D9ClippedH57Seed03.seed,D9ClippedH57Seed04.seed,D9ClippedH57Seed07.seed,D9ClippedH57Seed10.seed,D9ClippedH57Seed30.seed,D9ClippedH57Seed35.seed,D9ClippedH57Seed38.seed,D9ClippedH59Seed00.seed,UniformD9FiveH57Seed00.seed,UniformD9FiveH57Seed03.seed,UniformD9FiveH57Seed12.seed,UniformD9FiveH57Seed17.seed,UniformD9FiveH57Seed20.seed,UniformD9FiveH57Seed22.seed,UniformD9FiveH57Seed32.seed,UniformD9FiveH57Seed36.seed,UniformD9FiveH57Seed40.seed,UniformD9FiveH58Seed00.seed,UniformD9FiveH58Seed07.seed,UniformD9FiveH58Seed08.seed,UniformD9FiveH59Seed00.seed,UniformD9FiveH59Seed07.seed,UniformD9FiveH60Seed00.seed,UniformD91AllH57Seed00.seed,UniformD91AllH57Seed04.seed,UniformD91AllH57Seed06.seed,UniformD91AllH57Seed07.seed,UniformD91AllH57Seed09.seed,UniformD91AllH57Seed10.seed,UniformD91AllH57Seed11.seed,UniformD91AllH57Seed14.seed,UniformD91AllH57Seed18.seed,UniformD91AllH58Seed01.seed,UniformD91AllH58Seed02.seed,UniformD91AllH58Seed04.seed,UniformD91AllH58Seed05.seed,UniformD91AllH58Seed06.seed,UniformD91AllH58Seed08.seed,UniformD91AllH59Seed01.seed,UniformD91AllH59Seed03.seed,UniformD91AllH60Seed04.seed,UniformD91AllH61Seed00.seed]
theorem allWeights61 : graphSeeds61.map GraphSeed.weights = seedWeights61 := rfl
theorem allEnough61 : graphSeeds61.all (fun seed => decide (66-61 ≤ seed.target)) = true := by decide +kernel
theorem allPositive61 : graphSeeds61.all (fun seed => seed.weights.all (fun w => decide (1 ≤ w))) = true := by decide +kernel
def graphSeeds62 : List GraphSeed := [WeakH56Min00.seed,WeakH57Min03.seed,twoFourSeed,WeakH57Min00.seed,ramseyEightSeed,WeakH58Min03.seed,WeakH56Min12.seed,WeakH59Min00.seed,WeakH58Min04.seed,oneThreeSeed,WeakH56Min02.seed,WeakH58Min01.seed,WeakH56Min09.seed,WeakH57Min13.seed,WeakH56Min07.seed,WeakH56Min11.seed,WeakH58Min06.seed,WeakH56Min01.seed,WeakH58Min02.seed,WeakH57Min06.seed,WeakH58Min00.seed,WeakH56Min15.seed,WeakH59Min01.seed,ramseySevenSeed,WeakH57Min05.seed,WeakH56Min16.seed,WeakH56Min04.seed,WeakH57Min04.seed,WeakH58Min05.seed,H56Seed05.seed,WeakH57Min07.seed,WeakH56Min13.seed,WeakH59Min04.seed,WeakH57Min08.seed,H57Seed13.seed,H56Seed42.seed,H56Seed45.seed,H56Seed40.seed,H56Seed54.seed,H56Seed39.seed,ExtraMinH56Seed00.seed,ExtraMinH56Seed01.seed,ExtraMinH56Seed02.seed,ExtraMinH57Seed03.seed,ExtraMinH57Seed04.seed,ExtraMinH57Seed05.seed,ExtraMinH58Seed06.seed,ExtraMinH59Seed07.seed,Min5ReducedH57Seed00.seed,Min5ReducedH57Seed01.seed,Min5ReducedH58Seed02.seed,Min5ReducedH58Seed03.seed,Min5ReducedH58Seed04.seed,Min5ReducedH59Seed05.seed,Min5ReducedH59Seed06.seed,Min5ReducedH60Seed07.seed,Min5ReducedH60Seed08.seed,Min5ReducedH60Seed09.seed,Min5ReducedH61Seed10.seed,Min5ReducedH61Seed11.seed,Min5ReducedH62Seed12.seed,NineReducedH57Seed02.seed,NineReducedH57Seed03.seed,NineReducedH57Seed04.seed,NineReducedH57Seed11.seed,NineReducedH58Seed12.seed,D9ClippedH57Seed00.seed,D9ClippedH57Seed03.seed,D9ClippedH57Seed04.seed,D9ClippedH57Seed07.seed,D9ClippedH57Seed10.seed,D9ClippedH57Seed30.seed,D9ClippedH57Seed35.seed,D9ClippedH57Seed38.seed,D9ClippedH59Seed00.seed,UniformD9FiveH57Seed00.seed,UniformD9FiveH57Seed03.seed,UniformD9FiveH57Seed12.seed,UniformD9FiveH57Seed17.seed,UniformD9FiveH57Seed20.seed,UniformD9FiveH57Seed22.seed,UniformD9FiveH57Seed32.seed,UniformD9FiveH57Seed36.seed,UniformD9FiveH57Seed40.seed,UniformD9FiveH58Seed00.seed,UniformD9FiveH58Seed07.seed,UniformD9FiveH58Seed08.seed,UniformD9FiveH59Seed00.seed,UniformD9FiveH59Seed07.seed,UniformD9FiveH60Seed00.seed,UniformD91AllH57Seed00.seed,UniformD91AllH57Seed04.seed,UniformD91AllH57Seed06.seed,UniformD91AllH57Seed07.seed,UniformD91AllH57Seed09.seed,UniformD91AllH57Seed10.seed,UniformD91AllH57Seed11.seed,UniformD91AllH57Seed14.seed,UniformD91AllH57Seed18.seed,UniformD91AllH58Seed01.seed,UniformD91AllH58Seed02.seed,UniformD91AllH58Seed04.seed,UniformD91AllH58Seed05.seed,UniformD91AllH58Seed06.seed,UniformD91AllH58Seed08.seed,UniformD91AllH59Seed01.seed,UniformD91AllH59Seed03.seed,UniformD91AllH60Seed04.seed,UniformD91AllH61Seed00.seed]
theorem allWeights62 : graphSeeds62.map GraphSeed.weights = seedWeights62 := rfl
theorem allEnough62 : graphSeeds62.all (fun seed => decide (66-62 ≤ seed.target)) = true := by decide +kernel
theorem allPositive62 : graphSeeds62.all (fun seed => seed.weights.all (fun w => decide (1 ≤ w))) = true := by decide +kernel
def graphSeeds63 : List GraphSeed := [WeakH56Min00.seed,WeakH57Min03.seed,twoFourSeed,WeakH57Min00.seed,ramseyEightSeed,WeakH58Min03.seed,WeakH56Min12.seed,WeakH59Min00.seed,WeakH58Min04.seed,oneThreeSeed,WeakH56Min02.seed,WeakH58Min01.seed,WeakH56Min09.seed,WeakH57Min13.seed,WeakH56Min07.seed,WeakH56Min11.seed,WeakH58Min06.seed,WeakH56Min01.seed,WeakH58Min02.seed,WeakH57Min06.seed,WeakH58Min00.seed,WeakH56Min15.seed,WeakH59Min01.seed,ramseySevenSeed,WeakH57Min05.seed,WeakH56Min16.seed,WeakH56Min04.seed,WeakH57Min04.seed,WeakH58Min05.seed,H56Seed05.seed,WeakH57Min07.seed,WeakH56Min13.seed,WeakH59Min04.seed,WeakH57Min08.seed,H57Seed13.seed,H56Seed42.seed,H56Seed45.seed,H56Seed40.seed,H56Seed54.seed,H56Seed39.seed,ExtraMinH56Seed00.seed,ExtraMinH56Seed01.seed,ExtraMinH56Seed02.seed,ExtraMinH57Seed03.seed,ExtraMinH57Seed04.seed,ExtraMinH57Seed05.seed,ExtraMinH58Seed06.seed,ExtraMinH59Seed07.seed,Min5ReducedH57Seed00.seed,Min5ReducedH57Seed01.seed,Min5ReducedH58Seed02.seed,Min5ReducedH58Seed03.seed,Min5ReducedH58Seed04.seed,Min5ReducedH59Seed05.seed,Min5ReducedH59Seed06.seed,Min5ReducedH60Seed07.seed,Min5ReducedH60Seed08.seed,Min5ReducedH60Seed09.seed,Min5ReducedH61Seed10.seed,Min5ReducedH61Seed11.seed,Min5ReducedH62Seed12.seed,NineReducedH57Seed02.seed,NineReducedH57Seed03.seed,NineReducedH57Seed04.seed,NineReducedH57Seed11.seed,NineReducedH58Seed12.seed,D9ClippedH57Seed00.seed,D9ClippedH57Seed03.seed,D9ClippedH57Seed04.seed,D9ClippedH57Seed07.seed,D9ClippedH57Seed10.seed,D9ClippedH57Seed30.seed,D9ClippedH57Seed35.seed,D9ClippedH57Seed38.seed,D9ClippedH59Seed00.seed,UniformD9FiveH57Seed00.seed,UniformD9FiveH57Seed03.seed,UniformD9FiveH57Seed12.seed,UniformD9FiveH57Seed17.seed,UniformD9FiveH57Seed20.seed,UniformD9FiveH57Seed22.seed,UniformD9FiveH57Seed32.seed,UniformD9FiveH57Seed36.seed,UniformD9FiveH57Seed40.seed,UniformD9FiveH58Seed00.seed,UniformD9FiveH58Seed07.seed,UniformD9FiveH58Seed08.seed,UniformD9FiveH59Seed00.seed,UniformD9FiveH59Seed07.seed,UniformD9FiveH60Seed00.seed,UniformD91AllH57Seed00.seed,UniformD91AllH57Seed04.seed,UniformD91AllH57Seed06.seed,UniformD91AllH57Seed07.seed,UniformD91AllH57Seed09.seed,UniformD91AllH57Seed10.seed,UniformD91AllH57Seed11.seed,UniformD91AllH57Seed14.seed,UniformD91AllH57Seed18.seed,UniformD91AllH58Seed01.seed,UniformD91AllH58Seed02.seed,UniformD91AllH58Seed04.seed,UniformD91AllH58Seed05.seed,UniformD91AllH58Seed06.seed,UniformD91AllH58Seed08.seed,UniformD91AllH59Seed01.seed,UniformD91AllH59Seed03.seed,UniformD91AllH60Seed04.seed,UniformD91AllH61Seed00.seed]
theorem allWeights63 : graphSeeds63.map GraphSeed.weights = seedWeights63 := rfl
theorem allEnough63 : graphSeeds63.all (fun seed => decide (66-63 ≤ seed.target)) = true := by decide +kernel
theorem allPositive63 : graphSeeds63.all (fun seed => seed.weights.all (fun w => decide (1 ≤ w))) = true := by decide +kernel
def graphSeeds64 : List GraphSeed := [WeakH56Min00.seed,WeakH57Min03.seed,twoFourSeed,WeakH57Min00.seed,ramseyEightSeed,WeakH58Min03.seed,WeakH56Min12.seed,WeakH59Min00.seed,WeakH58Min04.seed,oneThreeSeed,WeakH56Min02.seed,WeakH58Min01.seed,WeakH56Min09.seed,WeakH57Min13.seed,WeakH56Min07.seed,WeakH56Min11.seed,WeakH58Min06.seed,WeakH56Min01.seed,WeakH58Min02.seed,WeakH57Min06.seed,WeakH58Min00.seed,WeakH56Min15.seed,WeakH59Min01.seed,ramseySevenSeed,WeakH57Min05.seed,WeakH56Min16.seed,WeakH56Min04.seed,WeakH57Min04.seed,WeakH58Min05.seed,H56Seed05.seed,WeakH57Min07.seed,WeakH56Min13.seed,WeakH59Min04.seed,WeakH57Min08.seed,H57Seed13.seed,H56Seed42.seed,H56Seed45.seed,H56Seed40.seed,H56Seed54.seed,H56Seed39.seed,ExtraMinH56Seed00.seed,ExtraMinH56Seed01.seed,ExtraMinH56Seed02.seed,ExtraMinH57Seed03.seed,ExtraMinH57Seed04.seed,ExtraMinH57Seed05.seed,ExtraMinH58Seed06.seed,ExtraMinH59Seed07.seed,Min5ReducedH57Seed00.seed,Min5ReducedH57Seed01.seed,Min5ReducedH58Seed02.seed,Min5ReducedH58Seed03.seed,Min5ReducedH58Seed04.seed,Min5ReducedH59Seed05.seed,Min5ReducedH59Seed06.seed,Min5ReducedH60Seed07.seed,Min5ReducedH60Seed08.seed,Min5ReducedH60Seed09.seed,Min5ReducedH61Seed10.seed,Min5ReducedH61Seed11.seed,Min5ReducedH62Seed12.seed,NineReducedH57Seed02.seed,NineReducedH57Seed03.seed,NineReducedH57Seed04.seed,NineReducedH57Seed11.seed,NineReducedH58Seed12.seed,D9ClippedH57Seed00.seed,D9ClippedH57Seed03.seed,D9ClippedH57Seed04.seed,D9ClippedH57Seed07.seed,D9ClippedH57Seed10.seed,D9ClippedH57Seed30.seed,D9ClippedH57Seed35.seed,D9ClippedH57Seed38.seed,D9ClippedH59Seed00.seed,UniformD9FiveH57Seed00.seed,UniformD9FiveH57Seed03.seed,UniformD9FiveH57Seed12.seed,UniformD9FiveH57Seed17.seed,UniformD9FiveH57Seed20.seed,UniformD9FiveH57Seed22.seed,UniformD9FiveH57Seed32.seed,UniformD9FiveH57Seed36.seed,UniformD9FiveH57Seed40.seed,UniformD9FiveH58Seed00.seed,UniformD9FiveH58Seed07.seed,UniformD9FiveH58Seed08.seed,UniformD9FiveH59Seed00.seed,UniformD9FiveH59Seed07.seed,UniformD9FiveH60Seed00.seed,UniformD91AllH57Seed00.seed,UniformD91AllH57Seed04.seed,UniformD91AllH57Seed06.seed,UniformD91AllH57Seed07.seed,UniformD91AllH57Seed09.seed,UniformD91AllH57Seed10.seed,UniformD91AllH57Seed11.seed,UniformD91AllH57Seed14.seed,UniformD91AllH57Seed18.seed,UniformD91AllH58Seed01.seed,UniformD91AllH58Seed02.seed,UniformD91AllH58Seed04.seed,UniformD91AllH58Seed05.seed,UniformD91AllH58Seed06.seed,UniformD91AllH58Seed08.seed,UniformD91AllH59Seed01.seed,UniformD91AllH59Seed03.seed,UniformD91AllH60Seed04.seed,UniformD91AllH61Seed00.seed]
theorem allWeights64 : graphSeeds64.map GraphSeed.weights = seedWeights64 := rfl
theorem allEnough64 : graphSeeds64.all (fun seed => decide (66-64 ≤ seed.target)) = true := by decide +kernel
theorem allPositive64 : graphSeeds64.all (fun seed => seed.weights.all (fun w => decide (1 ≤ w))) = true := by decide +kernel
def graphSeeds65 : List GraphSeed := [WeakH56Min00.seed,WeakH57Min03.seed,twoFourSeed,WeakH57Min00.seed,ramseyEightSeed,WeakH58Min03.seed,WeakH56Min12.seed,WeakH59Min00.seed,WeakH58Min04.seed,oneThreeSeed,WeakH56Min02.seed,WeakH58Min01.seed,WeakH56Min09.seed,WeakH57Min13.seed,WeakH56Min07.seed,WeakH56Min11.seed,WeakH58Min06.seed,WeakH56Min01.seed,WeakH58Min02.seed,WeakH57Min06.seed,WeakH58Min00.seed,WeakH56Min15.seed,WeakH59Min01.seed,ramseySevenSeed,WeakH57Min05.seed,WeakH56Min16.seed,WeakH56Min04.seed,WeakH57Min04.seed,WeakH58Min05.seed,H56Seed05.seed,WeakH57Min07.seed,WeakH56Min13.seed,WeakH59Min04.seed,WeakH57Min08.seed,H57Seed13.seed,H56Seed42.seed,H56Seed45.seed,H56Seed40.seed,H56Seed54.seed,H56Seed39.seed,ExtraMinH56Seed00.seed,ExtraMinH56Seed01.seed,ExtraMinH56Seed02.seed,ExtraMinH57Seed03.seed,ExtraMinH57Seed04.seed,ExtraMinH57Seed05.seed,ExtraMinH58Seed06.seed,ExtraMinH59Seed07.seed,Min5ReducedH57Seed00.seed,Min5ReducedH57Seed01.seed,Min5ReducedH58Seed02.seed,Min5ReducedH58Seed03.seed,Min5ReducedH58Seed04.seed,Min5ReducedH59Seed05.seed,Min5ReducedH59Seed06.seed,Min5ReducedH60Seed07.seed,Min5ReducedH60Seed08.seed,Min5ReducedH60Seed09.seed,Min5ReducedH61Seed10.seed,Min5ReducedH61Seed11.seed,Min5ReducedH62Seed12.seed,NineReducedH57Seed02.seed,NineReducedH57Seed03.seed,NineReducedH57Seed04.seed,NineReducedH57Seed11.seed,NineReducedH58Seed12.seed,D9ClippedH57Seed00.seed,D9ClippedH57Seed03.seed,D9ClippedH57Seed04.seed,D9ClippedH57Seed07.seed,D9ClippedH57Seed10.seed,D9ClippedH57Seed30.seed,D9ClippedH57Seed35.seed,D9ClippedH57Seed38.seed,D9ClippedH59Seed00.seed,UniformD9FiveH57Seed00.seed,UniformD9FiveH57Seed03.seed,UniformD9FiveH57Seed12.seed,UniformD9FiveH57Seed17.seed,UniformD9FiveH57Seed20.seed,UniformD9FiveH57Seed22.seed,UniformD9FiveH57Seed32.seed,UniformD9FiveH57Seed36.seed,UniformD9FiveH57Seed40.seed,UniformD9FiveH58Seed00.seed,UniformD9FiveH58Seed07.seed,UniformD9FiveH58Seed08.seed,UniformD9FiveH59Seed00.seed,UniformD9FiveH59Seed07.seed,UniformD9FiveH60Seed00.seed,UniformD91AllH57Seed00.seed,UniformD91AllH57Seed04.seed,UniformD91AllH57Seed06.seed,UniformD91AllH57Seed07.seed,UniformD91AllH57Seed09.seed,UniformD91AllH57Seed10.seed,UniformD91AllH57Seed11.seed,UniformD91AllH57Seed14.seed,UniformD91AllH57Seed18.seed,UniformD91AllH58Seed01.seed,UniformD91AllH58Seed02.seed,UniformD91AllH58Seed04.seed,UniformD91AllH58Seed05.seed,UniformD91AllH58Seed06.seed,UniformD91AllH58Seed08.seed,UniformD91AllH59Seed01.seed,UniformD91AllH59Seed03.seed,UniformD91AllH60Seed04.seed,UniformD91AllH61Seed00.seed]
theorem allWeights65 : graphSeeds65.map GraphSeed.weights = seedWeights65 := rfl
theorem allEnough65 : graphSeeds65.all (fun seed => decide (66-65 ≤ seed.target)) = true := by decide +kernel
theorem allPositive65 : graphSeeds65.all (fun seed => seed.weights.all (fun w => decide (1 ≤ w))) = true := by decide +kernel
def mode0 : CheckedMode (⟨91,8,57⟩ : Mode) where
  seeds := graphSeeds57
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough57 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive57 seed hs) w hw)
  boxes := items0
  cover := by rw [allWeights57,itemBoxes0]; exact covers57
  checked := checkedItems0
def mode1 : CheckedMode (⟨91,8,58⟩ : Mode) where
  seeds := graphSeeds58
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough58 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive58 seed hs) w hw)
  boxes := items1
  cover := by rw [allWeights58,itemBoxes1]; exact covers58
  checked := checkedItems1
def mode2 : CheckedMode (⟨91,8,59⟩ : Mode) where
  seeds := graphSeeds59
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough59 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive59 seed hs) w hw)
  boxes := items2
  cover := by rw [allWeights59,itemBoxes2]; exact covers59
  checked := checkedItems2
def mode3 : CheckedMode (⟨91,8,60⟩ : Mode) where
  seeds := graphSeeds60
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough60 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive60 seed hs) w hw)
  boxes := items3
  cover := by rw [allWeights60,itemBoxes3]; exact covers60
  checked := checkedItems3
def mode4 : CheckedMode (⟨91,8,61⟩ : Mode) where
  seeds := graphSeeds61
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough61 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive61 seed hs) w hw)
  boxes := items4
  cover := by rw [allWeights61,itemBoxes4]; exact covers61
  checked := checkedItems4
def mode5 : CheckedMode (⟨91,8,62⟩ : Mode) where
  seeds := graphSeeds62
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough62 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive62 seed hs) w hw)
  boxes := items5
  cover := by rw [allWeights62,itemBoxes5]; exact covers62
  checked := checkedItems5
def mode6 : CheckedMode (⟨91,8,63⟩ : Mode) where
  seeds := graphSeeds63
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough63 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive63 seed hs) w hw)
  boxes := items6
  cover := by rw [allWeights63,itemBoxes6]; exact covers63
  checked := checkedItems6
def mode7 : CheckedMode (⟨91,8,64⟩ : Mode) where
  seeds := graphSeeds64
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough64 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive64 seed hs) w hw)
  boxes := items7
  cover := by rw [allWeights64,itemBoxes7]; exact covers64
  checked := checkedItems7
def mode8 : CheckedMode (⟨91,8,65⟩ : Mode) where
  seeds := graphSeeds65
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough65 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive65 seed hs) w hw)
  boxes := items8
  cover := by rw [allWeights65,itemBoxes8]; exact covers65
  checked := checkedItems8
def mode9 : CheckedMode (⟨91,9,57⟩ : Mode) where
  seeds := graphSeeds57
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough57 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive57 seed hs) w hw)
  boxes := items9
  cover := by rw [allWeights57,itemBoxes9]; exact covers57
  checked := checkedItems9
def mode10 : CheckedMode (⟨91,9,58⟩ : Mode) where
  seeds := graphSeeds58
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough58 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive58 seed hs) w hw)
  boxes := items10
  cover := by rw [allWeights58,itemBoxes10]; exact covers58
  checked := checkedItems10
def mode11 : CheckedMode (⟨91,9,59⟩ : Mode) where
  seeds := graphSeeds59
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough59 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive59 seed hs) w hw)
  boxes := items11
  cover := by rw [allWeights59,itemBoxes11]; exact covers59
  checked := checkedItems11
def mode12 : CheckedMode (⟨91,9,60⟩ : Mode) where
  seeds := graphSeeds60
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough60 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive60 seed hs) w hw)
  boxes := items12
  cover := by rw [allWeights60,itemBoxes12]; exact covers60
  checked := checkedItems12
def mode13 : CheckedMode (⟨91,9,61⟩ : Mode) where
  seeds := graphSeeds61
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough61 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive61 seed hs) w hw)
  boxes := items13
  cover := by rw [allWeights61,itemBoxes13]; exact covers61
  checked := checkedItems13
def mode14 : CheckedMode (⟨91,9,62⟩ : Mode) where
  seeds := graphSeeds62
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough62 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive62 seed hs) w hw)
  boxes := items14
  cover := by rw [allWeights62,itemBoxes14]; exact covers62
  checked := checkedItems14
def mode15 : CheckedMode (⟨91,9,63⟩ : Mode) where
  seeds := graphSeeds63
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough63 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive63 seed hs) w hw)
  boxes := items15
  cover := by rw [allWeights63,itemBoxes15]; exact covers63
  checked := checkedItems15
def mode16 : CheckedMode (⟨91,9,64⟩ : Mode) where
  seeds := graphSeeds64
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough64 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive64 seed hs) w hw)
  boxes := items16
  cover := by rw [allWeights64,itemBoxes16]; exact covers64
  checked := checkedItems16
def mode17 : CheckedMode (⟨91,9,65⟩ : Mode) where
  seeds := graphSeeds65
  enough seed hs := of_decide_eq_true (List.all_eq_true.mp allEnough65 seed hs)
  positive seed hs w hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allPositive65 seed hs) w hw)
  boxes := items17
  cover := by rw [allWeights65,itemBoxes17]; exact covers65
  checked := checkedItems17
theorem covered (D H : ℕ) (star : D=8 ∨ D=9) (lo : 57 ≤ H) (hi : H ≤ 65) :
    Nonempty (CheckedMode ⟨91,D,H⟩) := by
  rcases star with rfl | rfl
  · interval_cases H
    · exact ⟨mode0⟩
    · exact ⟨mode1⟩
    · exact ⟨mode2⟩
    · exact ⟨mode3⟩
    · exact ⟨mode4⟩
    · exact ⟨mode5⟩
    · exact ⟨mode6⟩
    · exact ⟨mode7⟩
    · exact ⟨mode8⟩
  · interval_cases H
    · exact ⟨mode9⟩
    · exact ⟨mode10⟩
    · exact ⟨mode11⟩
    · exact ⟨mode12⟩
    · exact ⟨mode13⟩
    · exact ⟨mode14⟩
    · exact ⟨mode15⟩
    · exact ⟨mode16⟩
    · exact ⟨mode17⟩
theorem pivot_impossible_91 (G : SimpleGraph V)
    (tf : G.CliqueFree 3) (m : G.edgeFinset.card = 91) (bad : ∀ c, 52 ≤ loss G c univ)
    (minimum : ∀ a, 4 ≤ G.degree a) (maximum : ∀ a, G.degree a ≤ 9)
    (saturated : ∀ a b, a ≠ b → ¬ G.Adj a b → ∃ y, G.Adj a y ∧ G.Adj b y)
    (v : V) (star : G.degree v=8 ∨ G.degree v=9)
    (lo : 57 ≤ ∑ a ∈ G.neighborFinset v, G.degree a) : False := by
  let S := G.neighborFinset v
  let H := ∑ a ∈ S, G.degree a
  have ind (a : V) (ha : a ∈ S) (b : V) (hb : b ∈ S) : ¬ G.Adj a b := by
    intro edge
    exact tf {v,a,b} (is3Clique_triple_iff.mpr
      ⟨(G.mem_neighborFinset v a).mp ha,(G.mem_neighborFinset v b).mp hb,edge⟩)
  have sum := (core_edges_and_degrees G S ind).trans m
  change H+(G.induce (Sᶜ : Finset V)).edgeFinset.card=91 at sum
  have coreMin := independentCore_cross_switch_bound G S ∅ ind (by simp) (by simp) bad
  simp only [sum_empty,add_zero,mul_zero] at coreMin
  have hi : H ≤ 65 := by omega
  obtain ⟨rows⟩ := covered (G.degree v) H star lo hi
  exact CheckedMode.eliminates G tf 91 m (by decide) bad minimum maximum saturated v star rows
end Erdos23SwitchSat.Uniform
#print axioms Erdos23SwitchSat.Uniform.pivot_impossible_91
