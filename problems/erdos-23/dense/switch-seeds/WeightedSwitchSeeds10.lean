import WeightedSwitchGraph
import WeightedSwitchSeeds10Check00
import WeightedSwitchSeeds10Check01
import WeightedSwitchSeeds10Check02
import WeightedSwitchSeeds10Check03
import WeightedSwitchSeeds10Check04
import WeightedSwitchSeeds10Check05

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace H56Seed45
theorem verified : ProofTree.CheckedEntries (tree.checkEntry gain 10) tree :=
  (.split (.split (.split (.split (.split (.bucket checked0) (.split (.bucket checked1) (.bucket checked2))) (.split (.split (.bucket checked3) (.bucket checked4)) (.split (.bucket checked5) (.bucket checked6)))) (.split (.split (.split (.bucket checked7) (.bucket checked8)) (.split (.bucket checked9) (.bucket checked10))) (.split (.split (.bucket checked11) (.bucket checked12)) (.split (.bucket checked13) (.bucket checked14))))) (.split (.split (.split (.split (.bucket checked15) (.bucket checked16)) (.split (.bucket checked17) (.bucket checked18))) (.split (.split (.bucket checked19) (.bucket checked20)) (.split (.bucket checked21) (.bucket checked22)))) (.split (.split (.split (.bucket checked23) (.bucket checked24)) (.split (.bucket checked25) (.bucket checked26))) (.split (.split (.bucket checked27) (.bucket checked28)) (.split (.bucket checked29) (.bucket checked30)))))) (.split (.split (.split (.split (.split (.bucket checked31) (.bucket checked32)) (.split (.bucket checked33) (.bucket checked34))) (.split (.split (.bucket checked35) (.bucket checked36)) (.split (.bucket checked37) (.bucket checked38)))) (.split (.split (.split (.bucket checked39) (.bucket checked40)) (.split (.bucket checked41) (.bucket checked42))) (.split (.split (.bucket checked43) (.bucket checked44)) (.split (.bucket checked45) (.bucket checked46))))) (.split (.split (.split (.split (.bucket checked47) (.bucket checked48)) (.split (.bucket checked49) (.bucket checked50))) (.split (.split (.bucket checked51) (.bucket checked52)) (.split (.bucket checked53) (.bucket checked54)))) (.split (.split (.split (.bucket checked55) (.bucket checked56)) (.split (.bucket checked57) (.bucket checked58))) (.split (.split (.bucket checked59) (.bucket checked60)) (.split (.bucket checked61) (.bucket checked62)))))))
theorem closed : tree.checkUnsat 999 = true := by decide +kernel
def certificate : CertifiedSeed 10 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 10 verified.all 999 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end H56Seed45
end Erdos23SwitchSat
