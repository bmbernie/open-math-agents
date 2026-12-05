import WeightedSwitchGraph
import WeightedSwitch92Seed14Check00
import WeightedSwitch92Seed14Check01
import WeightedSwitch92Seed14Check02
import WeightedSwitch92Seed14Check03
import WeightedSwitch92Seed14Check04
import WeightedSwitch92Seed14Check05
import WeightedSwitch92Seed14Check06
import WeightedSwitch92Seed14Check07
import WeightedSwitch92Seed14Check08
import WeightedSwitch92Seed14Check09

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace m92Weak9_010
theorem verified : ProofTree.CheckedEntries (tree.checkEntry gain 10) tree :=
  (.split (.split (.split (.split (.split (.split (.bucket checked0) (.split (.bucket checked1) (.bucket checked2))) (.split (.split (.bucket checked3) (.bucket checked4)) (.split (.bucket checked5) (.bucket checked6)))) (.split (.split (.bucket checked7) (.split (.bucket checked8) (.bucket checked9))) (.split (.split (.bucket checked10) (.bucket checked11)) (.split (.bucket checked12) (.bucket checked13))))) (.split (.split (.split (.bucket checked14) (.split (.bucket checked15) (.bucket checked16))) (.split (.split (.bucket checked17) (.bucket checked18)) (.split (.bucket checked19) (.bucket checked20)))) (.split (.split (.split (.bucket checked21) (.bucket checked22)) (.split (.bucket checked23) (.bucket checked24))) (.split (.split (.bucket checked25) (.bucket checked26)) (.split (.bucket checked27) (.bucket checked28)))))) (.split (.split (.split (.split (.bucket checked29) (.split (.bucket checked30) (.bucket checked31))) (.split (.split (.bucket checked32) (.bucket checked33)) (.split (.bucket checked34) (.bucket checked35)))) (.split (.split (.bucket checked36) (.split (.bucket checked37) (.bucket checked38))) (.split (.split (.bucket checked39) (.bucket checked40)) (.split (.bucket checked41) (.bucket checked42))))) (.split (.split (.split (.bucket checked43) (.split (.bucket checked44) (.bucket checked45))) (.split (.split (.bucket checked46) (.bucket checked47)) (.split (.bucket checked48) (.bucket checked49)))) (.split (.split (.split (.bucket checked50) (.bucket checked51)) (.split (.bucket checked52) (.bucket checked53))) (.split (.split (.bucket checked54) (.bucket checked55)) (.split (.bucket checked56) (.bucket checked57))))))) (.split (.split (.split (.split (.split (.bucket checked58) (.split (.bucket checked59) (.bucket checked60))) (.split (.split (.bucket checked61) (.bucket checked62)) (.split (.bucket checked63) (.bucket checked64)))) (.split (.split (.bucket checked65) (.split (.bucket checked66) (.bucket checked67))) (.split (.split (.bucket checked68) (.bucket checked69)) (.split (.bucket checked70) (.bucket checked71))))) (.split (.split (.split (.bucket checked72) (.split (.bucket checked73) (.bucket checked74))) (.split (.split (.bucket checked75) (.bucket checked76)) (.split (.bucket checked77) (.bucket checked78)))) (.split (.split (.split (.bucket checked79) (.bucket checked80)) (.split (.bucket checked81) (.bucket checked82))) (.split (.split (.bucket checked83) (.bucket checked84)) (.split (.bucket checked85) (.bucket checked86)))))) (.split (.split (.split (.split (.bucket checked87) (.split (.bucket checked88) (.bucket checked89))) (.split (.split (.bucket checked90) (.bucket checked91)) (.split (.bucket checked92) (.bucket checked93)))) (.split (.split (.split (.bucket checked94) (.bucket checked95)) (.split (.bucket checked96) (.bucket checked97))) (.split (.split (.bucket checked98) (.bucket checked99)) (.split (.bucket checked100) (.bucket checked101))))) (.split (.split (.split (.bucket checked102) (.split (.bucket checked103) (.bucket checked104))) (.split (.split (.bucket checked105) (.bucket checked106)) (.split (.bucket checked107) (.bucket checked108)))) (.split (.split (.split (.bucket checked109) (.bucket checked110)) (.split (.bucket checked111) (.bucket checked112))) (.split (.split (.bucket checked113) (.bucket checked114)) (.split (.bucket checked115) (.bucket checked116))))))))
theorem closed : tree.checkUnsat 1866 = true := by decide +kernel
def certificate : CertifiedSeed 10 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 10 verified.all 1866 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end m92Weak9_010
end Erdos23SwitchSat
