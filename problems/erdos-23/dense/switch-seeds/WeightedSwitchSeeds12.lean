import WeightedSwitchGraph
import WeightedSwitchSeeds12Check00
import WeightedSwitchSeeds12Check01
import WeightedSwitchSeeds12Check02
import WeightedSwitchSeeds12Check03
import WeightedSwitchSeeds12Check04
import WeightedSwitchSeeds12Check05
import WeightedSwitchSeeds12Check06

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace H56Seed54
theorem verified : ProofTree.CheckedEntries (tree.checkEntry gain 10) tree :=
  (.split (.split (.split (.split (.split (.split (.bucket checked0) (.bucket checked1)) (.split (.bucket checked2) (.split (.bucket checked3) (.bucket checked4)))) (.split (.split (.bucket checked5) (.bucket checked6)) (.split (.bucket checked7) (.split (.bucket checked8) (.bucket checked9))))) (.split (.split (.split (.bucket checked10) (.bucket checked11)) (.split (.bucket checked12) (.split (.bucket checked13) (.bucket checked14)))) (.split (.split (.bucket checked15) (.bucket checked16)) (.split (.bucket checked17) (.split (.bucket checked18) (.bucket checked19)))))) (.split (.split (.split (.split (.bucket checked20) (.bucket checked21)) (.split (.bucket checked22) (.split (.bucket checked23) (.bucket checked24)))) (.split (.split (.bucket checked25) (.bucket checked26)) (.split (.bucket checked27) (.split (.bucket checked28) (.bucket checked29))))) (.split (.split (.split (.bucket checked30) (.bucket checked31)) (.split (.bucket checked32) (.split (.bucket checked33) (.bucket checked34)))) (.split (.split (.bucket checked35) (.split (.bucket checked36) (.bucket checked37))) (.split (.bucket checked38) (.split (.bucket checked39) (.bucket checked40))))))) (.split (.split (.split (.split (.split (.bucket checked41) (.bucket checked42)) (.split (.bucket checked43) (.split (.bucket checked44) (.bucket checked45)))) (.split (.split (.bucket checked46) (.bucket checked47)) (.split (.bucket checked48) (.split (.bucket checked49) (.bucket checked50))))) (.split (.split (.split (.bucket checked51) (.bucket checked52)) (.split (.bucket checked53) (.split (.bucket checked54) (.bucket checked55)))) (.split (.split (.bucket checked56) (.bucket checked57)) (.split (.bucket checked58) (.split (.bucket checked59) (.bucket checked60)))))) (.split (.split (.split (.split (.bucket checked61) (.bucket checked62)) (.split (.bucket checked63) (.split (.bucket checked64) (.bucket checked65)))) (.split (.split (.bucket checked66) (.bucket checked67)) (.split (.bucket checked68) (.split (.bucket checked69) (.bucket checked70))))) (.split (.split (.split (.bucket checked71) (.bucket checked72)) (.split (.bucket checked73) (.split (.bucket checked74) (.bucket checked75)))) (.split (.split (.bucket checked76) (.split (.bucket checked77) (.bucket checked78))) (.split (.bucket checked79) (.split (.bucket checked80) (.bucket checked81))))))))
theorem closed : tree.checkUnsat 1298 = true := by decide +kernel
def certificate : CertifiedSeed 10 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 10 verified.all 1298 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end H56Seed54
end Erdos23SwitchSat
