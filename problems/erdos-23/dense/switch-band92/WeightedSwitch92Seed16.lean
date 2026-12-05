import WeightedSwitchGraph
import WeightedSwitch92Seed16Check00
import WeightedSwitch92Seed16Check01
import WeightedSwitch92Seed16Check02
import WeightedSwitch92Seed16Check03
import WeightedSwitch92Seed16Check04
import WeightedSwitch92Seed16Check05
import WeightedSwitch92Seed16Check06
import WeightedSwitch92Seed16Check07
import WeightedSwitch92Seed16Check08

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace m92Weak9_014
theorem verified : ProofTree.CheckedEntries (tree.checkEntry gain 10) tree :=
  (.split (.split (.split (.split (.split (.split (.bucket checked0) (.split (.bucket checked1) (.bucket checked2))) (.split (.bucket checked3) (.split (.bucket checked4) (.bucket checked5)))) (.split (.split (.bucket checked6) (.split (.bucket checked7) (.bucket checked8))) (.split (.split (.bucket checked9) (.bucket checked10)) (.split (.bucket checked11) (.bucket checked12))))) (.split (.split (.split (.bucket checked13) (.split (.bucket checked14) (.bucket checked15))) (.split (.bucket checked16) (.split (.bucket checked17) (.bucket checked18)))) (.split (.split (.bucket checked19) (.split (.bucket checked20) (.bucket checked21))) (.split (.split (.bucket checked22) (.bucket checked23)) (.split (.bucket checked24) (.bucket checked25)))))) (.split (.split (.split (.split (.bucket checked26) (.split (.bucket checked27) (.bucket checked28))) (.split (.bucket checked29) (.split (.bucket checked30) (.bucket checked31)))) (.split (.split (.bucket checked32) (.split (.bucket checked33) (.bucket checked34))) (.split (.split (.bucket checked35) (.bucket checked36)) (.split (.bucket checked37) (.bucket checked38))))) (.split (.split (.split (.bucket checked39) (.split (.bucket checked40) (.bucket checked41))) (.split (.bucket checked42) (.split (.bucket checked43) (.bucket checked44)))) (.split (.split (.bucket checked45) (.split (.bucket checked46) (.bucket checked47))) (.split (.split (.bucket checked48) (.bucket checked49)) (.split (.bucket checked50) (.bucket checked51))))))) (.split (.split (.split (.split (.split (.bucket checked52) (.split (.bucket checked53) (.bucket checked54))) (.split (.bucket checked55) (.split (.bucket checked56) (.bucket checked57)))) (.split (.split (.bucket checked58) (.split (.bucket checked59) (.bucket checked60))) (.split (.split (.bucket checked61) (.bucket checked62)) (.split (.bucket checked63) (.bucket checked64))))) (.split (.split (.split (.bucket checked65) (.split (.bucket checked66) (.bucket checked67))) (.split (.bucket checked68) (.split (.bucket checked69) (.bucket checked70)))) (.split (.split (.bucket checked71) (.split (.bucket checked72) (.bucket checked73))) (.split (.split (.bucket checked74) (.bucket checked75)) (.split (.bucket checked76) (.bucket checked77)))))) (.split (.split (.split (.split (.bucket checked78) (.split (.bucket checked79) (.bucket checked80))) (.split (.bucket checked81) (.split (.bucket checked82) (.bucket checked83)))) (.split (.split (.bucket checked84) (.split (.bucket checked85) (.bucket checked86))) (.split (.split (.bucket checked87) (.bucket checked88)) (.split (.bucket checked89) (.bucket checked90))))) (.split (.split (.split (.bucket checked91) (.split (.bucket checked92) (.bucket checked93))) (.split (.bucket checked94) (.split (.bucket checked95) (.bucket checked96)))) (.split (.split (.bucket checked97) (.split (.bucket checked98) (.bucket checked99))) (.split (.split (.bucket checked100) (.bucket checked101)) (.split (.bucket checked102) (.bucket checked103))))))))
theorem closed : tree.checkUnsat 1657 = true := by decide +kernel
def certificate : CertifiedSeed 10 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 10 verified.all 1657 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end m92Weak9_014
end Erdos23SwitchSat
