import WeightedSwitchGraph
import WeightedSwitchSeeds13Check00
import WeightedSwitchSeeds13Check01
import WeightedSwitchSeeds13Check02
import WeightedSwitchSeeds13Check03
import WeightedSwitchSeeds13Check04
import WeightedSwitchSeeds13Check05
import WeightedSwitchSeeds13Check06
import WeightedSwitchSeeds13Check07
import WeightedSwitchSeeds13Check08
import WeightedSwitchSeeds13Check09
import WeightedSwitchSeeds13Check10
import WeightedSwitchSeeds13Check11
import WeightedSwitchSeeds13Check12
import WeightedSwitchSeeds13Check13

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace H56Seed39
theorem verified : ProofTree.CheckedEntries (tree.checkEntry gain 10) tree :=
  (.split (.split (.split (.split (.split (.split (.split (.bucket checked0) (.bucket checked1)) (.split (.bucket checked2) (.split (.bucket checked3) (.bucket checked4)))) (.split (.split (.bucket checked5) (.bucket checked6)) (.split (.bucket checked7) (.split (.bucket checked8) (.bucket checked9))))) (.split (.split (.split (.bucket checked10) (.bucket checked11)) (.split (.bucket checked12) (.split (.bucket checked13) (.bucket checked14)))) (.split (.split (.bucket checked15) (.bucket checked16)) (.split (.bucket checked17) (.split (.bucket checked18) (.bucket checked19)))))) (.split (.split (.split (.split (.bucket checked20) (.bucket checked21)) (.split (.bucket checked22) (.split (.bucket checked23) (.bucket checked24)))) (.split (.split (.bucket checked25) (.bucket checked26)) (.split (.bucket checked27) (.split (.bucket checked28) (.bucket checked29))))) (.split (.split (.split (.bucket checked30) (.bucket checked31)) (.split (.bucket checked32) (.split (.bucket checked33) (.bucket checked34)))) (.split (.split (.bucket checked35) (.bucket checked36)) (.split (.bucket checked37) (.split (.bucket checked38) (.bucket checked39))))))) (.split (.split (.split (.split (.split (.bucket checked40) (.bucket checked41)) (.split (.bucket checked42) (.split (.bucket checked43) (.bucket checked44)))) (.split (.split (.bucket checked45) (.bucket checked46)) (.split (.bucket checked47) (.split (.bucket checked48) (.bucket checked49))))) (.split (.split (.split (.bucket checked50) (.bucket checked51)) (.split (.bucket checked52) (.split (.bucket checked53) (.bucket checked54)))) (.split (.split (.bucket checked55) (.bucket checked56)) (.split (.bucket checked57) (.split (.bucket checked58) (.bucket checked59)))))) (.split (.split (.split (.split (.bucket checked60) (.bucket checked61)) (.split (.bucket checked62) (.split (.bucket checked63) (.bucket checked64)))) (.split (.split (.bucket checked65) (.bucket checked66)) (.split (.bucket checked67) (.split (.bucket checked68) (.bucket checked69))))) (.split (.split (.split (.bucket checked70) (.bucket checked71)) (.split (.bucket checked72) (.split (.bucket checked73) (.bucket checked74)))) (.split (.split (.bucket checked75) (.bucket checked76)) (.split (.bucket checked77) (.split (.bucket checked78) (.bucket checked79)))))))) (.split (.split (.split (.split (.split (.split (.bucket checked80) (.bucket checked81)) (.split (.bucket checked82) (.split (.bucket checked83) (.bucket checked84)))) (.split (.split (.bucket checked85) (.bucket checked86)) (.split (.bucket checked87) (.split (.bucket checked88) (.bucket checked89))))) (.split (.split (.split (.bucket checked90) (.bucket checked91)) (.split (.bucket checked92) (.split (.bucket checked93) (.bucket checked94)))) (.split (.split (.bucket checked95) (.bucket checked96)) (.split (.bucket checked97) (.split (.bucket checked98) (.bucket checked99)))))) (.split (.split (.split (.split (.bucket checked100) (.bucket checked101)) (.split (.bucket checked102) (.split (.bucket checked103) (.bucket checked104)))) (.split (.split (.bucket checked105) (.bucket checked106)) (.split (.bucket checked107) (.split (.bucket checked108) (.bucket checked109))))) (.split (.split (.split (.bucket checked110) (.bucket checked111)) (.split (.bucket checked112) (.split (.bucket checked113) (.bucket checked114)))) (.split (.split (.bucket checked115) (.bucket checked116)) (.split (.bucket checked117) (.split (.bucket checked118) (.bucket checked119))))))) (.split (.split (.split (.split (.split (.bucket checked120) (.bucket checked121)) (.split (.bucket checked122) (.split (.bucket checked123) (.bucket checked124)))) (.split (.split (.bucket checked125) (.bucket checked126)) (.split (.bucket checked127) (.split (.bucket checked128) (.bucket checked129))))) (.split (.split (.split (.bucket checked130) (.bucket checked131)) (.split (.bucket checked132) (.split (.bucket checked133) (.bucket checked134)))) (.split (.split (.bucket checked135) (.bucket checked136)) (.split (.bucket checked137) (.split (.bucket checked138) (.bucket checked139)))))) (.split (.split (.split (.split (.bucket checked140) (.bucket checked141)) (.split (.bucket checked142) (.split (.bucket checked143) (.bucket checked144)))) (.split (.split (.bucket checked145) (.bucket checked146)) (.split (.bucket checked147) (.split (.bucket checked148) (.bucket checked149))))) (.split (.split (.split (.bucket checked150) (.bucket checked151)) (.split (.bucket checked152) (.split (.bucket checked153) (.bucket checked154)))) (.split (.split (.bucket checked155) (.bucket checked156)) (.split (.bucket checked157) (.split (.bucket checked158) (.bucket checked159)))))))))
theorem closed : tree.checkUnsat 2559 = true := by decide +kernel
def certificate : CertifiedSeed 10 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 10 verified.all 2559 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end H56Seed39
end Erdos23SwitchSat
