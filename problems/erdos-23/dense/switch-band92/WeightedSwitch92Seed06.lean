import WeightedSwitchGraph
import WeightedSwitch92Seed06Check00
import WeightedSwitch92Seed06Check01
import WeightedSwitch92Seed06Check02
import WeightedSwitch92Seed06Check03
import WeightedSwitch92Seed06Check04
import WeightedSwitch92Seed06Check05
import WeightedSwitch92Seed06Check06
import WeightedSwitch92Seed06Check07

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace m92Weak8_013
theorem verified : ProofTree.CheckedEntries (tree.checkEntry gain 9) tree :=
  (.split (.split (.split (.split (.split (.split (.bucket checked0) (.bucket checked1)) (.split (.bucket checked2) (.split (.bucket checked3) (.bucket checked4)))) (.split (.split (.bucket checked5) (.split (.bucket checked6) (.bucket checked7))) (.split (.bucket checked8) (.split (.bucket checked9) (.bucket checked10))))) (.split (.split (.split (.bucket checked11) (.bucket checked12)) (.split (.bucket checked13) (.split (.bucket checked14) (.bucket checked15)))) (.split (.split (.bucket checked16) (.split (.bucket checked17) (.bucket checked18))) (.split (.bucket checked19) (.split (.bucket checked20) (.bucket checked21)))))) (.split (.split (.split (.split (.bucket checked22) (.bucket checked23)) (.split (.bucket checked24) (.split (.bucket checked25) (.bucket checked26)))) (.split (.split (.bucket checked27) (.split (.bucket checked28) (.bucket checked29))) (.split (.bucket checked30) (.split (.bucket checked31) (.bucket checked32))))) (.split (.split (.split (.bucket checked33) (.split (.bucket checked34) (.bucket checked35))) (.split (.bucket checked36) (.split (.bucket checked37) (.bucket checked38)))) (.split (.split (.bucket checked39) (.split (.bucket checked40) (.bucket checked41))) (.split (.bucket checked42) (.split (.bucket checked43) (.bucket checked44))))))) (.split (.split (.split (.split (.split (.bucket checked45) (.bucket checked46)) (.split (.bucket checked47) (.split (.bucket checked48) (.bucket checked49)))) (.split (.split (.bucket checked50) (.split (.bucket checked51) (.bucket checked52))) (.split (.bucket checked53) (.split (.bucket checked54) (.bucket checked55))))) (.split (.split (.split (.bucket checked56) (.bucket checked57)) (.split (.bucket checked58) (.split (.bucket checked59) (.bucket checked60)))) (.split (.split (.bucket checked61) (.split (.bucket checked62) (.bucket checked63))) (.split (.bucket checked64) (.split (.bucket checked65) (.bucket checked66)))))) (.split (.split (.split (.split (.bucket checked67) (.bucket checked68)) (.split (.bucket checked69) (.split (.bucket checked70) (.bucket checked71)))) (.split (.split (.bucket checked72) (.split (.bucket checked73) (.bucket checked74))) (.split (.bucket checked75) (.split (.bucket checked76) (.bucket checked77))))) (.split (.split (.split (.bucket checked78) (.split (.bucket checked79) (.bucket checked80))) (.split (.bucket checked81) (.split (.bucket checked82) (.bucket checked83)))) (.split (.split (.bucket checked84) (.split (.bucket checked85) (.bucket checked86))) (.split (.bucket checked87) (.split (.bucket checked88) (.bucket checked89))))))))
theorem closed : tree.checkUnsat 1425 = true := by decide +kernel
def certificate : CertifiedSeed 9 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 9 verified.all 1425 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end m92Weak8_013
end Erdos23SwitchSat
