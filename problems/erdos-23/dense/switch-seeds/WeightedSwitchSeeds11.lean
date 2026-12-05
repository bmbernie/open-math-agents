import WeightedSwitchGraph
import WeightedSwitchSeeds11Check00
import WeightedSwitchSeeds11Check01
import WeightedSwitchSeeds11Check02
import WeightedSwitchSeeds11Check03
import WeightedSwitchSeeds11Check04
import WeightedSwitchSeeds11Check05
import WeightedSwitchSeeds11Check06

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace H56Seed40
theorem verified : ProofTree.CheckedEntries (tree.checkEntry gain 10) tree :=
  (.split (.split (.split (.split (.split (.split (.bucket checked0) (.bucket checked1)) (.split (.bucket checked2) (.split (.bucket checked3) (.bucket checked4)))) (.split (.split (.bucket checked5) (.bucket checked6)) (.split (.bucket checked7) (.split (.bucket checked8) (.bucket checked9))))) (.split (.split (.split (.bucket checked10) (.bucket checked11)) (.split (.bucket checked12) (.split (.bucket checked13) (.bucket checked14)))) (.split (.split (.bucket checked15) (.bucket checked16)) (.split (.bucket checked17) (.split (.bucket checked18) (.bucket checked19)))))) (.split (.split (.split (.split (.bucket checked20) (.bucket checked21)) (.split (.bucket checked22) (.split (.bucket checked23) (.bucket checked24)))) (.split (.split (.bucket checked25) (.bucket checked26)) (.split (.bucket checked27) (.split (.bucket checked28) (.bucket checked29))))) (.split (.split (.split (.bucket checked30) (.bucket checked31)) (.split (.bucket checked32) (.split (.bucket checked33) (.bucket checked34)))) (.split (.split (.bucket checked35) (.bucket checked36)) (.split (.bucket checked37) (.split (.bucket checked38) (.bucket checked39))))))) (.split (.split (.split (.split (.split (.bucket checked40) (.bucket checked41)) (.split (.bucket checked42) (.split (.bucket checked43) (.bucket checked44)))) (.split (.split (.bucket checked45) (.bucket checked46)) (.split (.bucket checked47) (.split (.bucket checked48) (.bucket checked49))))) (.split (.split (.split (.bucket checked50) (.bucket checked51)) (.split (.bucket checked52) (.split (.bucket checked53) (.bucket checked54)))) (.split (.split (.bucket checked55) (.bucket checked56)) (.split (.bucket checked57) (.split (.bucket checked58) (.bucket checked59)))))) (.split (.split (.split (.split (.bucket checked60) (.bucket checked61)) (.split (.bucket checked62) (.split (.bucket checked63) (.bucket checked64)))) (.split (.split (.bucket checked65) (.bucket checked66)) (.split (.bucket checked67) (.split (.bucket checked68) (.bucket checked69))))) (.split (.split (.split (.bucket checked70) (.bucket checked71)) (.split (.bucket checked72) (.split (.bucket checked73) (.bucket checked74)))) (.split (.split (.bucket checked75) (.split (.bucket checked76) (.bucket checked77))) (.split (.bucket checked78) (.split (.bucket checked79) (.bucket checked80))))))))
theorem closed : tree.checkUnsat 1281 = true := by decide +kernel
def certificate : CertifiedSeed 10 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 10 verified.all 1281 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end H56Seed40
end Erdos23SwitchSat
