import WeightedSwitchGraph
import WeightedSwitchNineSeed05Check00
import WeightedSwitchNineSeed05Check01
import WeightedSwitchNineSeed05Check02
import WeightedSwitchNineSeed05Check03
import WeightedSwitchNineSeed05Check04
import WeightedSwitchNineSeed05Check05
import WeightedSwitchNineSeed05Check06
import WeightedSwitchNineSeed05Check07
import WeightedSwitchNineSeed05Check08
import WeightedSwitchNineSeed05Check09

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace D9ClippedH57Seed00
theorem verified : ProofTree.CheckedEntries (tree.checkEntry gain 9) tree :=
  (.split (.split (.split (.split (.split (.split (.bucket checked0) (.split (.bucket checked1) (.bucket checked2))) (.split (.bucket checked3) (.split (.bucket checked4) (.bucket checked5)))) (.split (.split (.bucket checked6) (.split (.bucket checked7) (.bucket checked8))) (.split (.split (.bucket checked9) (.bucket checked10)) (.split (.bucket checked11) (.bucket checked12))))) (.split (.split (.split (.bucket checked13) (.split (.bucket checked14) (.bucket checked15))) (.split (.split (.bucket checked16) (.bucket checked17)) (.split (.bucket checked18) (.bucket checked19)))) (.split (.split (.bucket checked20) (.split (.bucket checked21) (.bucket checked22))) (.split (.split (.bucket checked23) (.bucket checked24)) (.split (.bucket checked25) (.bucket checked26)))))) (.split (.split (.split (.split (.bucket checked27) (.split (.bucket checked28) (.bucket checked29))) (.split (.split (.bucket checked30) (.bucket checked31)) (.split (.bucket checked32) (.bucket checked33)))) (.split (.split (.bucket checked34) (.split (.bucket checked35) (.bucket checked36))) (.split (.split (.bucket checked37) (.bucket checked38)) (.split (.bucket checked39) (.bucket checked40))))) (.split (.split (.split (.bucket checked41) (.split (.bucket checked42) (.bucket checked43))) (.split (.split (.bucket checked44) (.bucket checked45)) (.split (.bucket checked46) (.bucket checked47)))) (.split (.split (.bucket checked48) (.split (.bucket checked49) (.bucket checked50))) (.split (.split (.bucket checked51) (.bucket checked52)) (.split (.bucket checked53) (.bucket checked54))))))) (.split (.split (.split (.split (.split (.bucket checked55) (.split (.bucket checked56) (.bucket checked57))) (.split (.split (.bucket checked58) (.bucket checked59)) (.split (.bucket checked60) (.bucket checked61)))) (.split (.split (.bucket checked62) (.split (.bucket checked63) (.bucket checked64))) (.split (.split (.bucket checked65) (.bucket checked66)) (.split (.bucket checked67) (.bucket checked68))))) (.split (.split (.split (.bucket checked69) (.split (.bucket checked70) (.bucket checked71))) (.split (.split (.bucket checked72) (.bucket checked73)) (.split (.bucket checked74) (.bucket checked75)))) (.split (.split (.bucket checked76) (.split (.bucket checked77) (.bucket checked78))) (.split (.split (.bucket checked79) (.bucket checked80)) (.split (.bucket checked81) (.bucket checked82)))))) (.split (.split (.split (.split (.bucket checked83) (.split (.bucket checked84) (.bucket checked85))) (.split (.split (.bucket checked86) (.bucket checked87)) (.split (.bucket checked88) (.bucket checked89)))) (.split (.split (.bucket checked90) (.split (.bucket checked91) (.bucket checked92))) (.split (.split (.bucket checked93) (.bucket checked94)) (.split (.bucket checked95) (.bucket checked96))))) (.split (.split (.split (.bucket checked97) (.split (.bucket checked98) (.bucket checked99))) (.split (.split (.bucket checked100) (.bucket checked101)) (.split (.bucket checked102) (.bucket checked103)))) (.split (.split (.bucket checked104) (.split (.bucket checked105) (.bucket checked106))) (.split (.split (.bucket checked107) (.bucket checked108)) (.split (.bucket checked109) (.bucket checked110))))))))
theorem closed : tree.checkUnsat 1769 = true := by decide +kernel
def certificate : CertifiedSeed 9 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 9 verified.all 1769 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end D9ClippedH57Seed00
end Erdos23SwitchSat
