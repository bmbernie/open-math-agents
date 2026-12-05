import WeightedSwitchGraph
import WeightedSwitchMinFiveSeed04Check00
import WeightedSwitchMinFiveSeed04Check01
import WeightedSwitchMinFiveSeed04Check02
import WeightedSwitchMinFiveSeed04Check03
import WeightedSwitchMinFiveSeed04Check04
import WeightedSwitchMinFiveSeed04Check05

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace Min5ReducedH58Seed04
theorem verified : ProofTree.CheckedEntries (tree.checkEntry gain 8) tree :=
  (.split (.split (.split (.split (.split (.split (.bucket checked0) (.bucket checked1)) (.split (.bucket checked2) (.bucket checked3))) (.split (.split (.bucket checked4) (.bucket checked5)) (.split (.bucket checked6) (.bucket checked7)))) (.split (.split (.split (.bucket checked8) (.bucket checked9)) (.split (.bucket checked10) (.bucket checked11))) (.split (.split (.bucket checked12) (.bucket checked13)) (.split (.bucket checked14) (.split (.bucket checked15) (.bucket checked16)))))) (.split (.split (.split (.split (.bucket checked17) (.bucket checked18)) (.split (.bucket checked19) (.bucket checked20))) (.split (.split (.bucket checked21) (.bucket checked22)) (.split (.bucket checked23) (.bucket checked24)))) (.split (.split (.split (.bucket checked25) (.bucket checked26)) (.split (.bucket checked27) (.bucket checked28))) (.split (.split (.bucket checked29) (.bucket checked30)) (.split (.bucket checked31) (.split (.bucket checked32) (.bucket checked33))))))) (.split (.split (.split (.split (.split (.bucket checked34) (.bucket checked35)) (.split (.bucket checked36) (.bucket checked37))) (.split (.split (.bucket checked38) (.bucket checked39)) (.split (.bucket checked40) (.bucket checked41)))) (.split (.split (.split (.bucket checked42) (.bucket checked43)) (.split (.bucket checked44) (.bucket checked45))) (.split (.split (.bucket checked46) (.bucket checked47)) (.split (.bucket checked48) (.split (.bucket checked49) (.bucket checked50)))))) (.split (.split (.split (.split (.bucket checked51) (.bucket checked52)) (.split (.bucket checked53) (.bucket checked54))) (.split (.split (.bucket checked55) (.bucket checked56)) (.split (.bucket checked57) (.split (.bucket checked58) (.bucket checked59))))) (.split (.split (.split (.bucket checked60) (.bucket checked61)) (.split (.bucket checked62) (.bucket checked63))) (.split (.split (.bucket checked64) (.bucket checked65)) (.split (.bucket checked66) (.split (.bucket checked67) (.bucket checked68))))))))
theorem closed : tree.checkUnsat 1099 = true := by decide +kernel
def certificate : CertifiedSeed 8 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 8 verified.all 1099 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end Min5ReducedH58Seed04
end Erdos23SwitchSat
