import WeightedSwitchGraph
import WeightedSwitch92Seed09Check00
import WeightedSwitch92Seed09Check01
import WeightedSwitch92Seed09Check02
import WeightedSwitch92Seed09Check03
import WeightedSwitch92Seed09Check04
import WeightedSwitch92Seed09Check05
import WeightedSwitch92Seed09Check06
import WeightedSwitch92Seed09Check07
import WeightedSwitch92Seed09Check08
import WeightedSwitch92Seed09Check09
import WeightedSwitch92Seed09Check10
import WeightedSwitch92Seed09Check11

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace m92Weak9_002
theorem verified : ProofTree.CheckedEntries (tree.checkEntry gain 10) tree :=
  (.split (.split (.split (.split (.split (.split (.split (.bucket checked0) (.bucket checked1)) (.split (.bucket checked2) (.bucket checked3))) (.split (.split (.bucket checked4) (.bucket checked5)) (.split (.bucket checked6) (.bucket checked7)))) (.split (.split (.split (.bucket checked8) (.bucket checked9)) (.split (.bucket checked10) (.bucket checked11))) (.split (.split (.bucket checked12) (.bucket checked13)) (.split (.bucket checked14) (.split (.bucket checked15) (.bucket checked16)))))) (.split (.split (.split (.split (.bucket checked17) (.bucket checked18)) (.split (.bucket checked19) (.bucket checked20))) (.split (.split (.bucket checked21) (.bucket checked22)) (.split (.bucket checked23) (.bucket checked24)))) (.split (.split (.split (.bucket checked25) (.bucket checked26)) (.split (.bucket checked27) (.bucket checked28))) (.split (.split (.bucket checked29) (.bucket checked30)) (.split (.bucket checked31) (.split (.bucket checked32) (.bucket checked33))))))) (.split (.split (.split (.split (.split (.bucket checked34) (.bucket checked35)) (.split (.bucket checked36) (.bucket checked37))) (.split (.split (.bucket checked38) (.bucket checked39)) (.split (.bucket checked40) (.bucket checked41)))) (.split (.split (.split (.bucket checked42) (.bucket checked43)) (.split (.bucket checked44) (.bucket checked45))) (.split (.split (.bucket checked46) (.bucket checked47)) (.split (.bucket checked48) (.split (.bucket checked49) (.bucket checked50)))))) (.split (.split (.split (.split (.bucket checked51) (.bucket checked52)) (.split (.bucket checked53) (.bucket checked54))) (.split (.split (.bucket checked55) (.bucket checked56)) (.split (.bucket checked57) (.bucket checked58)))) (.split (.split (.split (.bucket checked59) (.bucket checked60)) (.split (.bucket checked61) (.bucket checked62))) (.split (.split (.bucket checked63) (.bucket checked64)) (.split (.bucket checked65) (.split (.bucket checked66) (.bucket checked67)))))))) (.split (.split (.split (.split (.split (.split (.bucket checked68) (.bucket checked69)) (.split (.bucket checked70) (.bucket checked71))) (.split (.split (.bucket checked72) (.bucket checked73)) (.split (.bucket checked74) (.bucket checked75)))) (.split (.split (.split (.bucket checked76) (.bucket checked77)) (.split (.bucket checked78) (.bucket checked79))) (.split (.split (.bucket checked80) (.bucket checked81)) (.split (.bucket checked82) (.split (.bucket checked83) (.bucket checked84)))))) (.split (.split (.split (.split (.bucket checked85) (.bucket checked86)) (.split (.bucket checked87) (.bucket checked88))) (.split (.split (.bucket checked89) (.bucket checked90)) (.split (.bucket checked91) (.bucket checked92)))) (.split (.split (.split (.bucket checked93) (.bucket checked94)) (.split (.bucket checked95) (.bucket checked96))) (.split (.split (.bucket checked97) (.bucket checked98)) (.split (.bucket checked99) (.split (.bucket checked100) (.bucket checked101))))))) (.split (.split (.split (.split (.split (.bucket checked102) (.bucket checked103)) (.split (.bucket checked104) (.bucket checked105))) (.split (.split (.bucket checked106) (.bucket checked107)) (.split (.bucket checked108) (.bucket checked109)))) (.split (.split (.split (.bucket checked110) (.bucket checked111)) (.split (.bucket checked112) (.bucket checked113))) (.split (.split (.bucket checked114) (.bucket checked115)) (.split (.bucket checked116) (.split (.bucket checked117) (.bucket checked118)))))) (.split (.split (.split (.split (.bucket checked119) (.bucket checked120)) (.split (.bucket checked121) (.bucket checked122))) (.split (.split (.bucket checked123) (.bucket checked124)) (.split (.bucket checked125) (.bucket checked126)))) (.split (.split (.split (.bucket checked127) (.bucket checked128)) (.split (.bucket checked129) (.bucket checked130))) (.split (.split (.bucket checked131) (.bucket checked132)) (.split (.bucket checked133) (.split (.bucket checked134) (.bucket checked135)))))))))
theorem closed : tree.checkUnsat 2172 = true := by decide +kernel
def certificate : CertifiedSeed 10 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 10 verified.all 2172 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end m92Weak9_002
end Erdos23SwitchSat
