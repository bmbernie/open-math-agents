import WeightedSwitchGraph
import WeightedSwitchNineSeed06Check00
import WeightedSwitchNineSeed06Check01
import WeightedSwitchNineSeed06Check02
import WeightedSwitchNineSeed06Check03

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace D9ClippedH57Seed03
theorem verified : ProofTree.CheckedEntries (tree.checkEntry gain 9) tree :=
  (.split (.split (.split (.split (.split (.bucket checked0) (.bucket checked1)) (.split (.bucket checked2) (.split (.bucket checked3) (.bucket checked4)))) (.split (.split (.bucket checked5) (.bucket checked6)) (.split (.bucket checked7) (.split (.bucket checked8) (.bucket checked9))))) (.split (.split (.split (.bucket checked10) (.bucket checked11)) (.split (.bucket checked12) (.split (.bucket checked13) (.bucket checked14)))) (.split (.split (.bucket checked15) (.split (.bucket checked16) (.bucket checked17))) (.split (.bucket checked18) (.split (.bucket checked19) (.bucket checked20)))))) (.split (.split (.split (.split (.bucket checked21) (.bucket checked22)) (.split (.bucket checked23) (.split (.bucket checked24) (.bucket checked25)))) (.split (.split (.bucket checked26) (.split (.bucket checked27) (.bucket checked28))) (.split (.bucket checked29) (.split (.bucket checked30) (.bucket checked31))))) (.split (.split (.split (.bucket checked32) (.bucket checked33)) (.split (.bucket checked34) (.split (.bucket checked35) (.bucket checked36)))) (.split (.split (.bucket checked37) (.split (.bucket checked38) (.bucket checked39))) (.split (.bucket checked40) (.split (.bucket checked41) (.bucket checked42)))))))
theorem closed : tree.checkUnsat 686 = true := by decide +kernel
def certificate : CertifiedSeed 9 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 9 verified.all 686 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end D9ClippedH57Seed03
end Erdos23SwitchSat
