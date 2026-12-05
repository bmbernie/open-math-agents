import WeightedSwitchGraph
import WeightedSwitchUniformSeed00Check00
import WeightedSwitchUniformSeed00Check01
import WeightedSwitchUniformSeed00Check02
import WeightedSwitchUniformSeed00Check03
import WeightedSwitchUniformSeed00Check04
import WeightedSwitchUniformSeed00Check05
import WeightedSwitchUniformSeed00Check06
import WeightedSwitchUniformSeed00Check07
import WeightedSwitchUniformSeed01Check00
import WeightedSwitchUniformSeed01Check01
import WeightedSwitchUniformSeed01Check02
import WeightedSwitchUniformSeed01Check03
import WeightedSwitchUniformSeed01Check04
import WeightedSwitchUniformSeed01Check05
import WeightedSwitchUniformSeed01Check06
import WeightedSwitchUniformSeed02Check00
import WeightedSwitchUniformSeed02Check01
import WeightedSwitchUniformSeed03Data
import WeightedSwitchUniformSeed04Data
import WeightedSwitchUniformSeed05Check00
import WeightedSwitchUniformSeed05Check01
import WeightedSwitchUniformSeed06Data
import WeightedSwitchUniformSeed07Check00
import WeightedSwitchUniformSeed07Check01
import WeightedSwitchUniformSeed08Data
import WeightedSwitchUniformSeed09Data
import WeightedSwitchUniformSeed10Data
import WeightedSwitchUniformSeed11Data
import WeightedSwitchUniformSeed12Data
import WeightedSwitchUniformSeed13Data
import WeightedSwitchUniformSeed14Data
import WeightedSwitchUniformSeed15Check00
import WeightedSwitchUniformSeed15Check01
import WeightedSwitchUniformSeed15Check02
import WeightedSwitchUniformSeed16Check00
import WeightedSwitchUniformSeed16Check01
import WeightedSwitchUniformSeed16Check02
import WeightedSwitchUniformSeed17Check00
import WeightedSwitchUniformSeed17Check01
import WeightedSwitchUniformSeed18Data
import WeightedSwitchUniformSeed19Data
import WeightedSwitchUniformSeed20Data
import WeightedSwitchUniformSeed21Data
import WeightedSwitchUniformSeed22Check00
import WeightedSwitchUniformSeed22Check01
import WeightedSwitchUniformSeed23Data
import WeightedSwitchUniformSeed24Check00
import WeightedSwitchUniformSeed24Check01
import WeightedSwitchUniformSeed24Check02
import WeightedSwitchUniformSeed25Check00
import WeightedSwitchUniformSeed25Check01
import WeightedSwitchUniformSeed26Data
import WeightedSwitchUniformSeed27Data
import WeightedSwitchUniformSeed28Data
import WeightedSwitchUniformSeed29Data
import WeightedSwitchUniformSeed30Data
import WeightedSwitchUniformSeed31Data
import WeightedSwitchUniformSeed32Data
import WeightedSwitchUniformSeed33Data

namespace Erdos23SwitchSat
open Packed
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace UniformD9FiveH57Seed00
theorem verified : Tree.CheckedEntries (tree.checkEntry gain 9) tree :=
  (.split (.split (.split (.split (.split (.split (.split (.bucket checked0) (.split (.bucket checked1) (.bucket checked2))) (.split (.bucket checked3) (.split (.bucket checked4) (.bucket checked5)))) (.split (.split (.bucket checked6) (.split (.bucket checked7) (.bucket checked8))) (.split (.bucket checked9) (.split (.bucket checked10) (.bucket checked11))))) (.split (.split (.split (.bucket checked12) (.split (.bucket checked13) (.bucket checked14))) (.split (.bucket checked15) (.split (.bucket checked16) (.bucket checked17)))) (.split (.split (.bucket checked18) (.split (.bucket checked19) (.bucket checked20))) (.split (.bucket checked21) (.split (.bucket checked22) (.bucket checked23)))))) (.split (.split (.split (.split (.bucket checked24) (.split (.bucket checked25) (.bucket checked26))) (.split (.bucket checked27) (.split (.bucket checked28) (.bucket checked29)))) (.split (.split (.bucket checked30) (.split (.bucket checked31) (.bucket checked32))) (.split (.bucket checked33) (.split (.bucket checked34) (.bucket checked35))))) (.split (.split (.split (.bucket checked36) (.split (.bucket checked37) (.bucket checked38))) (.split (.bucket checked39) (.split (.bucket checked40) (.bucket checked41)))) (.split (.split (.bucket checked42) (.split (.bucket checked43) (.bucket checked44))) (.split (.bucket checked45) (.split (.bucket checked46) (.bucket checked47))))))) (.split (.split (.split (.split (.split (.bucket checked48) (.split (.bucket checked49) (.bucket checked50))) (.split (.bucket checked51) (.split (.bucket checked52) (.bucket checked53)))) (.split (.split (.bucket checked54) (.split (.bucket checked55) (.bucket checked56))) (.split (.bucket checked57) (.split (.bucket checked58) (.bucket checked59))))) (.split (.split (.split (.bucket checked60) (.split (.bucket checked61) (.bucket checked62))) (.split (.bucket checked63) (.split (.bucket checked64) (.bucket checked65)))) (.split (.split (.bucket checked66) (.split (.bucket checked67) (.bucket checked68))) (.split (.bucket checked69) (.split (.bucket checked70) (.bucket checked71)))))) (.split (.split (.split (.split (.bucket checked72) (.split (.bucket checked73) (.bucket checked74))) (.split (.bucket checked75) (.split (.bucket checked76) (.bucket checked77)))) (.split (.split (.bucket checked78) (.split (.bucket checked79) (.bucket checked80))) (.split (.bucket checked81) (.split (.bucket checked82) (.bucket checked83))))) (.split (.split (.split (.bucket checked84) (.split (.bucket checked85) (.bucket checked86))) (.split (.bucket checked87) (.split (.bucket checked88) (.bucket checked89)))) (.split (.split (.bucket checked90) (.split (.bucket checked91) (.bucket checked92))) (.split (.bucket checked93) (.split (.bucket checked94) (.bucket checked95)))))))) (.split (.split (.split (.split (.split (.split (.bucket checked96) (.split (.bucket checked97) (.bucket checked98))) (.split (.bucket checked99) (.split (.bucket checked100) (.bucket checked101)))) (.split (.split (.bucket checked102) (.split (.bucket checked103) (.bucket checked104))) (.split (.bucket checked105) (.split (.bucket checked106) (.bucket checked107))))) (.split (.split (.split (.bucket checked108) (.split (.bucket checked109) (.bucket checked110))) (.split (.bucket checked111) (.split (.bucket checked112) (.bucket checked113)))) (.split (.split (.bucket checked114) (.split (.bucket checked115) (.bucket checked116))) (.split (.bucket checked117) (.split (.bucket checked118) (.bucket checked119)))))) (.split (.split (.split (.split (.bucket checked120) (.split (.bucket checked121) (.bucket checked122))) (.split (.bucket checked123) (.split (.bucket checked124) (.bucket checked125)))) (.split (.split (.bucket checked126) (.split (.bucket checked127) (.bucket checked128))) (.split (.bucket checked129) (.split (.bucket checked130) (.bucket checked131))))) (.split (.split (.split (.bucket checked132) (.split (.bucket checked133) (.bucket checked134))) (.split (.bucket checked135) (.split (.bucket checked136) (.bucket checked137)))) (.split (.split (.bucket checked138) (.split (.bucket checked139) (.bucket checked140))) (.split (.bucket checked141) (.split (.bucket checked142) (.bucket checked143))))))) (.split (.split (.split (.split (.split (.bucket checked144) (.split (.bucket checked145) (.bucket checked146))) (.split (.bucket checked147) (.split (.bucket checked148) (.bucket checked149)))) (.split (.split (.bucket checked150) (.split (.bucket checked151) (.bucket checked152))) (.split (.bucket checked153) (.split (.bucket checked154) (.bucket checked155))))) (.split (.split (.split (.bucket checked156) (.split (.bucket checked157) (.bucket checked158))) (.split (.bucket checked159) (.split (.bucket checked160) (.bucket checked161)))) (.split (.split (.bucket checked162) (.split (.bucket checked163) (.bucket checked164))) (.split (.bucket checked165) (.split (.bucket checked166) (.bucket checked167)))))) (.split (.split (.split (.split (.bucket checked168) (.split (.bucket checked169) (.bucket checked170))) (.split (.bucket checked171) (.split (.bucket checked172) (.bucket checked173)))) (.split (.split (.bucket checked174) (.split (.bucket checked175) (.bucket checked176))) (.split (.bucket checked177) (.split (.bucket checked178) (.bucket checked179))))) (.split (.split (.split (.bucket checked180) (.split (.bucket checked181) (.bucket checked182))) (.split (.bucket checked183) (.split (.bucket checked184) (.bucket checked185)))) (.split (.split (.bucket checked186) (.split (.bucket checked187) (.bucket checked188))) (.split (.bucket checked189) (.split (.bucket checked190) (.bucket checked191)))))))))
theorem closed : tree.checkUnsat 3057 = true := by decide +kernel
def certificate : CertifiedSeed 9 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 9 (by decide +kernel) verified.all 3057 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end UniformD9FiveH57Seed00

namespace UniformD9FiveH57Seed03
theorem verified : Tree.CheckedEntries (tree.checkEntry gain 9) tree :=
  (.split (.split (.split (.split (.split (.split (.split (.bucket checked0) (.bucket checked1)) (.split (.bucket checked2) (.split (.bucket checked3) (.bucket checked4)))) (.split (.split (.bucket checked5) (.bucket checked6)) (.split (.bucket checked7) (.split (.bucket checked8) (.bucket checked9))))) (.split (.split (.split (.bucket checked10) (.bucket checked11)) (.split (.bucket checked12) (.split (.bucket checked13) (.bucket checked14)))) (.split (.split (.bucket checked15) (.split (.bucket checked16) (.bucket checked17))) (.split (.bucket checked18) (.split (.bucket checked19) (.bucket checked20)))))) (.split (.split (.split (.split (.bucket checked21) (.bucket checked22)) (.split (.bucket checked23) (.split (.bucket checked24) (.bucket checked25)))) (.split (.split (.bucket checked26) (.bucket checked27)) (.split (.bucket checked28) (.split (.bucket checked29) (.bucket checked30))))) (.split (.split (.split (.bucket checked31) (.bucket checked32)) (.split (.bucket checked33) (.split (.bucket checked34) (.bucket checked35)))) (.split (.split (.bucket checked36) (.split (.bucket checked37) (.bucket checked38))) (.split (.bucket checked39) (.split (.bucket checked40) (.bucket checked41))))))) (.split (.split (.split (.split (.split (.bucket checked42) (.bucket checked43)) (.split (.bucket checked44) (.split (.bucket checked45) (.bucket checked46)))) (.split (.split (.bucket checked47) (.bucket checked48)) (.split (.bucket checked49) (.split (.bucket checked50) (.bucket checked51))))) (.split (.split (.split (.bucket checked52) (.bucket checked53)) (.split (.bucket checked54) (.split (.bucket checked55) (.bucket checked56)))) (.split (.split (.bucket checked57) (.split (.bucket checked58) (.bucket checked59))) (.split (.bucket checked60) (.split (.bucket checked61) (.bucket checked62)))))) (.split (.split (.split (.split (.bucket checked63) (.bucket checked64)) (.split (.bucket checked65) (.split (.bucket checked66) (.bucket checked67)))) (.split (.split (.bucket checked68) (.bucket checked69)) (.split (.bucket checked70) (.split (.bucket checked71) (.bucket checked72))))) (.split (.split (.split (.bucket checked73) (.bucket checked74)) (.split (.bucket checked75) (.split (.bucket checked76) (.bucket checked77)))) (.split (.split (.bucket checked78) (.split (.bucket checked79) (.bucket checked80))) (.split (.bucket checked81) (.split (.bucket checked82) (.bucket checked83)))))))) (.split (.split (.split (.split (.split (.split (.bucket checked84) (.bucket checked85)) (.split (.bucket checked86) (.split (.bucket checked87) (.bucket checked88)))) (.split (.split (.bucket checked89) (.bucket checked90)) (.split (.bucket checked91) (.split (.bucket checked92) (.bucket checked93))))) (.split (.split (.split (.bucket checked94) (.bucket checked95)) (.split (.bucket checked96) (.split (.bucket checked97) (.bucket checked98)))) (.split (.split (.bucket checked99) (.split (.bucket checked100) (.bucket checked101))) (.split (.bucket checked102) (.split (.bucket checked103) (.bucket checked104)))))) (.split (.split (.split (.split (.bucket checked105) (.bucket checked106)) (.split (.bucket checked107) (.split (.bucket checked108) (.bucket checked109)))) (.split (.split (.bucket checked110) (.bucket checked111)) (.split (.bucket checked112) (.split (.bucket checked113) (.bucket checked114))))) (.split (.split (.split (.bucket checked115) (.bucket checked116)) (.split (.bucket checked117) (.split (.bucket checked118) (.bucket checked119)))) (.split (.split (.bucket checked120) (.split (.bucket checked121) (.bucket checked122))) (.split (.bucket checked123) (.split (.bucket checked124) (.bucket checked125))))))) (.split (.split (.split (.split (.split (.bucket checked126) (.bucket checked127)) (.split (.bucket checked128) (.split (.bucket checked129) (.bucket checked130)))) (.split (.split (.bucket checked131) (.bucket checked132)) (.split (.bucket checked133) (.split (.bucket checked134) (.bucket checked135))))) (.split (.split (.split (.bucket checked136) (.bucket checked137)) (.split (.bucket checked138) (.split (.bucket checked139) (.bucket checked140)))) (.split (.split (.bucket checked141) (.split (.bucket checked142) (.bucket checked143))) (.split (.bucket checked144) (.split (.bucket checked145) (.bucket checked146)))))) (.split (.split (.split (.split (.bucket checked147) (.bucket checked148)) (.split (.bucket checked149) (.split (.bucket checked150) (.bucket checked151)))) (.split (.split (.bucket checked152) (.bucket checked153)) (.split (.bucket checked154) (.split (.bucket checked155) (.bucket checked156))))) (.split (.split (.split (.bucket checked157) (.bucket checked158)) (.split (.bucket checked159) (.split (.bucket checked160) (.bucket checked161)))) (.split (.split (.bucket checked162) (.split (.bucket checked163) (.bucket checked164))) (.split (.bucket checked165) (.split (.bucket checked166) (.bucket checked167)))))))))
theorem closed : tree.checkUnsat 2684 = true := by decide +kernel
def certificate : CertifiedSeed 9 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 9 (by decide +kernel) verified.all 2684 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end UniformD9FiveH57Seed03

namespace UniformD9FiveH57Seed12
theorem verified : Tree.CheckedEntries (tree.checkEntry gain 9) tree :=
  (.split (.split (.split (.split (.split (.bucket checked0) (.bucket checked1)) (.split (.bucket checked2) (.bucket checked3))) (.split (.split (.bucket checked4) (.bucket checked5)) (.split (.bucket checked6) (.bucket checked7)))) (.split (.split (.split (.bucket checked8) (.bucket checked9)) (.split (.bucket checked10) (.bucket checked11))) (.split (.split (.bucket checked12) (.bucket checked13)) (.split (.bucket checked14) (.bucket checked15))))) (.split (.split (.split (.split (.bucket checked16) (.bucket checked17)) (.split (.bucket checked18) (.bucket checked19))) (.split (.split (.bucket checked20) (.bucket checked21)) (.split (.bucket checked22) (.bucket checked23)))) (.split (.split (.split (.bucket checked24) (.bucket checked25)) (.split (.bucket checked26) (.bucket checked27))) (.split (.split (.bucket checked28) (.bucket checked29)) (.split (.bucket checked30) (.bucket checked31))))))
theorem closed : tree.checkUnsat 504 = true := by decide +kernel
def certificate : CertifiedSeed 9 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 9 (by decide +kernel) verified.all 504 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end UniformD9FiveH57Seed12

namespace UniformD9FiveH57Seed17
theorem verified : Tree.CheckedEntries (tree.checkEntry gain 9) tree :=
  (.split (.split (.split (.split (.bucket checked0) (.bucket checked1)) (.split (.bucket checked2) (.split (.bucket checked3) (.bucket checked4)))) (.split (.split (.bucket checked5) (.bucket checked6)) (.split (.bucket checked7) (.split (.bucket checked8) (.bucket checked9))))) (.split (.split (.split (.bucket checked10) (.bucket checked11)) (.split (.bucket checked12) (.split (.bucket checked13) (.bucket checked14)))) (.split (.split (.bucket checked15) (.bucket checked16)) (.split (.bucket checked17) (.split (.bucket checked18) (.bucket checked19))))))
theorem closed : tree.checkUnsat 318 = true := by decide +kernel
def certificate : CertifiedSeed 9 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 9 (by decide +kernel) verified.all 318 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end UniformD9FiveH57Seed17

namespace UniformD9FiveH57Seed20
theorem verified : Tree.CheckedEntries (tree.checkEntry gain 9) tree :=
  (.split (.split (.split (.split (.bucket checked0) (.bucket checked1)) (.split (.bucket checked2) (.split (.bucket checked3) (.bucket checked4)))) (.split (.split (.bucket checked5) (.split (.bucket checked6) (.bucket checked7))) (.split (.bucket checked8) (.split (.bucket checked9) (.bucket checked10))))) (.split (.split (.split (.bucket checked11) (.bucket checked12)) (.split (.bucket checked13) (.split (.bucket checked14) (.bucket checked15)))) (.split (.split (.bucket checked16) (.split (.bucket checked17) (.bucket checked18))) (.split (.bucket checked19) (.split (.bucket checked20) (.bucket checked21))))))
theorem closed : tree.checkUnsat 339 = true := by decide +kernel
def certificate : CertifiedSeed 9 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 9 (by decide +kernel) verified.all 339 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end UniformD9FiveH57Seed20

namespace UniformD9FiveH57Seed22
theorem verified : Tree.CheckedEntries (tree.checkEntry gain 9) tree :=
  (.split (.split (.split (.split (.split (.bucket checked0) (.bucket checked1)) (.split (.bucket checked2) (.split (.bucket checked3) (.bucket checked4)))) (.split (.split (.bucket checked5) (.bucket checked6)) (.split (.bucket checked7) (.split (.bucket checked8) (.bucket checked9))))) (.split (.split (.split (.bucket checked10) (.bucket checked11)) (.split (.bucket checked12) (.split (.bucket checked13) (.bucket checked14)))) (.split (.split (.bucket checked15) (.split (.bucket checked16) (.bucket checked17))) (.split (.bucket checked18) (.split (.bucket checked19) (.bucket checked20)))))) (.split (.split (.split (.split (.bucket checked21) (.bucket checked22)) (.split (.bucket checked23) (.split (.bucket checked24) (.bucket checked25)))) (.split (.split (.bucket checked26) (.split (.bucket checked27) (.bucket checked28))) (.split (.bucket checked29) (.split (.bucket checked30) (.bucket checked31))))) (.split (.split (.split (.bucket checked32) (.bucket checked33)) (.split (.bucket checked34) (.split (.bucket checked35) (.bucket checked36)))) (.split (.split (.bucket checked37) (.split (.bucket checked38) (.bucket checked39))) (.split (.bucket checked40) (.split (.bucket checked41) (.bucket checked42)))))))
theorem closed : tree.checkUnsat 687 = true := by decide +kernel
def certificate : CertifiedSeed 9 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 9 (by decide +kernel) verified.all 687 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end UniformD9FiveH57Seed22

namespace UniformD9FiveH57Seed32
theorem verified : Tree.CheckedEntries (tree.checkEntry gain 9) tree :=
  (.split (.bucket checked0) (.bucket checked1))
theorem closed : tree.checkUnsat 22 = true := by decide +kernel
def certificate : CertifiedSeed 9 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 9 (by decide +kernel) verified.all 22 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end UniformD9FiveH57Seed32

namespace UniformD9FiveH57Seed36
theorem verified : Tree.CheckedEntries (tree.checkEntry gain 9) tree :=
  (.split (.split (.split (.split (.bucket checked0) (.split (.bucket checked1) (.bucket checked2))) (.split (.split (.bucket checked3) (.bucket checked4)) (.split (.bucket checked5) (.bucket checked6)))) (.split (.split (.bucket checked7) (.split (.bucket checked8) (.bucket checked9))) (.split (.split (.bucket checked10) (.bucket checked11)) (.split (.bucket checked12) (.bucket checked13))))) (.split (.split (.split (.bucket checked14) (.split (.bucket checked15) (.bucket checked16))) (.split (.split (.bucket checked17) (.bucket checked18)) (.split (.bucket checked19) (.bucket checked20)))) (.split (.split (.bucket checked21) (.split (.bucket checked22) (.bucket checked23))) (.split (.split (.bucket checked24) (.bucket checked25)) (.split (.bucket checked26) (.bucket checked27))))))
theorem closed : tree.checkUnsat 440 = true := by decide +kernel
def certificate : CertifiedSeed 9 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 9 (by decide +kernel) verified.all 440 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end UniformD9FiveH57Seed36

namespace UniformD9FiveH57Seed40
theorem verified : Tree.CheckedEntries (tree.checkEntry gain 9) tree :=
  (.split (.split (.bucket checked0) (.bucket checked1)) (.split (.bucket checked2) (.bucket checked3)))
theorem closed : tree.checkUnsat 51 = true := by decide +kernel
def certificate : CertifiedSeed 9 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 9 (by decide +kernel) verified.all 51 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end UniformD9FiveH57Seed40

namespace UniformD9FiveH58Seed00
theorem verified : Tree.CheckedEntries (tree.checkEntry gain 8) tree :=
  (.split (.split (.split (.bucket checked0) (.split (.bucket checked1) (.bucket checked2))) (.split (.bucket checked3) (.split (.bucket checked4) (.bucket checked5)))) (.split (.split (.bucket checked6) (.split (.bucket checked7) (.bucket checked8))) (.split (.bucket checked9) (.split (.bucket checked10) (.bucket checked11)))))
theorem closed : tree.checkUnsat 192 = true := by decide +kernel
def certificate : CertifiedSeed 8 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 8 (by decide +kernel) verified.all 192 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end UniformD9FiveH58Seed00

namespace UniformD9FiveH58Seed07
theorem verified : Tree.CheckedEntries (tree.checkEntry gain 8) tree :=
  (.split (.split (.split (.bucket checked0) (.bucket checked1)) (.split (.bucket checked2) (.bucket checked3))) (.split (.split (.bucket checked4) (.bucket checked5)) (.split (.bucket checked6) (.bucket checked7))))
theorem closed : tree.checkUnsat 119 = true := by decide +kernel
def certificate : CertifiedSeed 8 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 8 (by decide +kernel) verified.all 119 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end UniformD9FiveH58Seed07

namespace UniformD9FiveH58Seed08
theorem verified : Tree.CheckedEntries (tree.checkEntry gain 8) tree :=
  (.split (.bucket checked0) (.split (.bucket checked1) (.bucket checked2)))
theorem closed : tree.checkUnsat 35 = true := by decide +kernel
def certificate : CertifiedSeed 8 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 8 (by decide +kernel) verified.all 35 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end UniformD9FiveH58Seed08

namespace UniformD9FiveH59Seed00
theorem verified : Tree.CheckedEntries (tree.checkEntry gain 7) tree :=
  (.split (.bucket checked0) (.split (.bucket checked1) (.bucket checked2)))
theorem closed : tree.checkUnsat 39 = true := by decide +kernel
def certificate : CertifiedSeed 7 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 7 (by decide +kernel) verified.all 39 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end UniformD9FiveH59Seed00

namespace UniformD9FiveH59Seed07
theorem verified : Tree.CheckedEntries (tree.checkEntry gain 7) tree :=
  (.split (.bucket checked0) (.bucket checked1))
theorem closed : tree.checkUnsat 18 = true := by decide +kernel
def certificate : CertifiedSeed 7 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 7 (by decide +kernel) verified.all 18 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end UniformD9FiveH59Seed07

namespace UniformD9FiveH60Seed00
theorem verified : Tree.CheckedEntries (tree.checkEntry gain 6) tree :=
  (.split (.split (.bucket checked0) (.bucket checked1)) (.split (.bucket checked2) (.bucket checked3)))
theorem closed : tree.checkUnsat 64 = true := by decide +kernel
def certificate : CertifiedSeed 6 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 6 (by decide +kernel) verified.all 64 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end UniformD9FiveH60Seed00

namespace UniformD91AllH57Seed00
theorem verified : Tree.CheckedEntries (tree.checkEntry gain 9) tree :=
  (.split (.split (.split (.split (.split (.split (.bucket checked0) (.bucket checked1)) (.split (.bucket checked2) (.bucket checked3))) (.split (.split (.bucket checked4) (.bucket checked5)) (.split (.bucket checked6) (.bucket checked7)))) (.split (.split (.split (.bucket checked8) (.bucket checked9)) (.split (.bucket checked10) (.bucket checked11))) (.split (.split (.bucket checked12) (.bucket checked13)) (.split (.bucket checked14) (.split (.bucket checked15) (.bucket checked16)))))) (.split (.split (.split (.split (.bucket checked17) (.bucket checked18)) (.split (.bucket checked19) (.bucket checked20))) (.split (.split (.bucket checked21) (.bucket checked22)) (.split (.bucket checked23) (.split (.bucket checked24) (.bucket checked25))))) (.split (.split (.split (.bucket checked26) (.bucket checked27)) (.split (.bucket checked28) (.bucket checked29))) (.split (.split (.bucket checked30) (.bucket checked31)) (.split (.bucket checked32) (.split (.bucket checked33) (.bucket checked34))))))) (.split (.split (.split (.split (.split (.bucket checked35) (.bucket checked36)) (.split (.bucket checked37) (.bucket checked38))) (.split (.split (.bucket checked39) (.bucket checked40)) (.split (.bucket checked41) (.bucket checked42)))) (.split (.split (.split (.bucket checked43) (.bucket checked44)) (.split (.bucket checked45) (.bucket checked46))) (.split (.split (.bucket checked47) (.bucket checked48)) (.split (.bucket checked49) (.split (.bucket checked50) (.bucket checked51)))))) (.split (.split (.split (.split (.bucket checked52) (.bucket checked53)) (.split (.bucket checked54) (.bucket checked55))) (.split (.split (.bucket checked56) (.bucket checked57)) (.split (.bucket checked58) (.split (.bucket checked59) (.bucket checked60))))) (.split (.split (.split (.bucket checked61) (.bucket checked62)) (.split (.bucket checked63) (.bucket checked64))) (.split (.split (.bucket checked65) (.bucket checked66)) (.split (.bucket checked67) (.split (.bucket checked68) (.bucket checked69))))))))
theorem closed : tree.checkUnsat 1107 = true := by decide +kernel
def certificate : CertifiedSeed 9 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 9 (by decide +kernel) verified.all 1107 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end UniformD91AllH57Seed00

namespace UniformD91AllH57Seed04
theorem verified : Tree.CheckedEntries (tree.checkEntry gain 9) tree :=
  (.split (.split (.split (.split (.split (.bucket checked0) (.split (.bucket checked1) (.bucket checked2))) (.split (.bucket checked3) (.split (.bucket checked4) (.bucket checked5)))) (.split (.split (.bucket checked6) (.split (.bucket checked7) (.bucket checked8))) (.split (.bucket checked9) (.split (.bucket checked10) (.bucket checked11))))) (.split (.split (.split (.bucket checked12) (.split (.bucket checked13) (.bucket checked14))) (.split (.bucket checked15) (.split (.bucket checked16) (.bucket checked17)))) (.split (.split (.bucket checked18) (.split (.bucket checked19) (.bucket checked20))) (.split (.bucket checked21) (.split (.bucket checked22) (.bucket checked23)))))) (.split (.split (.split (.split (.bucket checked24) (.split (.bucket checked25) (.bucket checked26))) (.split (.bucket checked27) (.split (.bucket checked28) (.bucket checked29)))) (.split (.split (.bucket checked30) (.split (.bucket checked31) (.bucket checked32))) (.split (.bucket checked33) (.split (.bucket checked34) (.bucket checked35))))) (.split (.split (.split (.bucket checked36) (.split (.bucket checked37) (.bucket checked38))) (.split (.bucket checked39) (.split (.bucket checked40) (.bucket checked41)))) (.split (.split (.bucket checked42) (.split (.bucket checked43) (.bucket checked44))) (.split (.split (.bucket checked45) (.bucket checked46)) (.split (.bucket checked47) (.bucket checked48)))))))
theorem closed : tree.checkUnsat 780 = true := by decide +kernel
def certificate : CertifiedSeed 9 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 9 (by decide +kernel) verified.all 780 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end UniformD91AllH57Seed04

namespace UniformD91AllH57Seed06
theorem verified : Tree.CheckedEntries (tree.checkEntry gain 9) tree :=
  (.split (.split (.split (.split (.bucket checked0) (.split (.bucket checked1) (.bucket checked2))) (.split (.bucket checked3) (.split (.bucket checked4) (.bucket checked5)))) (.split (.split (.bucket checked6) (.split (.bucket checked7) (.bucket checked8))) (.split (.split (.bucket checked9) (.bucket checked10)) (.split (.bucket checked11) (.bucket checked12))))) (.split (.split (.split (.bucket checked13) (.split (.bucket checked14) (.bucket checked15))) (.split (.bucket checked16) (.split (.bucket checked17) (.bucket checked18)))) (.split (.split (.bucket checked19) (.split (.bucket checked20) (.bucket checked21))) (.split (.split (.bucket checked22) (.bucket checked23)) (.split (.bucket checked24) (.bucket checked25))))))
theorem closed : tree.checkUnsat 402 = true := by decide +kernel
def certificate : CertifiedSeed 9 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 9 (by decide +kernel) verified.all 402 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end UniformD91AllH57Seed06

namespace UniformD91AllH57Seed07
theorem verified : Tree.CheckedEntries (tree.checkEntry gain 9) tree :=
  (.split (.split (.split (.bucket checked0) (.split (.bucket checked1) (.bucket checked2))) (.split (.split (.bucket checked3) (.bucket checked4)) (.split (.bucket checked5) (.bucket checked6)))) (.split (.split (.split (.bucket checked7) (.bucket checked8)) (.split (.bucket checked9) (.bucket checked10))) (.split (.split (.bucket checked11) (.bucket checked12)) (.split (.bucket checked13) (.bucket checked14)))))
theorem closed : tree.checkUnsat 225 = true := by decide +kernel
def certificate : CertifiedSeed 9 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 9 (by decide +kernel) verified.all 225 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end UniformD91AllH57Seed07

namespace UniformD91AllH57Seed09
theorem verified : Tree.CheckedEntries (tree.checkEntry gain 9) tree :=
  (.split (.split (.split (.bucket checked0) (.split (.bucket checked1) (.bucket checked2))) (.split (.split (.bucket checked3) (.bucket checked4)) (.split (.bucket checked5) (.bucket checked6)))) (.split (.split (.split (.bucket checked7) (.bucket checked8)) (.split (.bucket checked9) (.bucket checked10))) (.split (.split (.bucket checked11) (.bucket checked12)) (.split (.bucket checked13) (.bucket checked14)))))
theorem closed : tree.checkUnsat 236 = true := by decide +kernel
def certificate : CertifiedSeed 9 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 9 (by decide +kernel) verified.all 236 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end UniformD91AllH57Seed09

namespace UniformD91AllH57Seed10
theorem verified : Tree.CheckedEntries (tree.checkEntry gain 9) tree :=
  (.bucket checked0)
theorem closed : tree.checkUnsat 6 = true := by decide +kernel
def certificate : CertifiedSeed 9 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 9 (by decide +kernel) verified.all 6 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end UniformD91AllH57Seed10

namespace UniformD91AllH57Seed11
theorem verified : Tree.CheckedEntries (tree.checkEntry gain 9) tree :=
  (.split (.split (.split (.split (.bucket checked0) (.bucket checked1)) (.split (.bucket checked2) (.bucket checked3))) (.split (.split (.bucket checked4) (.bucket checked5)) (.split (.bucket checked6) (.bucket checked7)))) (.split (.split (.split (.bucket checked8) (.bucket checked9)) (.split (.bucket checked10) (.bucket checked11))) (.split (.split (.bucket checked12) (.bucket checked13)) (.split (.bucket checked14) (.bucket checked15)))))
theorem closed : tree.checkUnsat 254 = true := by decide +kernel
def certificate : CertifiedSeed 9 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 9 (by decide +kernel) verified.all 254 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end UniformD91AllH57Seed11

namespace UniformD91AllH57Seed14
theorem verified : Tree.CheckedEntries (tree.checkEntry gain 9) tree :=
  (.split (.split (.split (.split (.bucket checked0) (.split (.bucket checked1) (.bucket checked2))) (.split (.split (.bucket checked3) (.bucket checked4)) (.split (.bucket checked5) (.bucket checked6)))) (.split (.split (.split (.bucket checked7) (.bucket checked8)) (.split (.bucket checked9) (.bucket checked10))) (.split (.split (.bucket checked11) (.bucket checked12)) (.split (.bucket checked13) (.bucket checked14))))) (.split (.split (.split (.split (.bucket checked15) (.bucket checked16)) (.split (.bucket checked17) (.bucket checked18))) (.split (.split (.bucket checked19) (.bucket checked20)) (.split (.bucket checked21) (.bucket checked22)))) (.split (.split (.split (.bucket checked23) (.bucket checked24)) (.split (.bucket checked25) (.bucket checked26))) (.split (.split (.bucket checked27) (.bucket checked28)) (.split (.bucket checked29) (.bucket checked30))))))
theorem closed : tree.checkUnsat 488 = true := by decide +kernel
def certificate : CertifiedSeed 9 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 9 (by decide +kernel) verified.all 488 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end UniformD91AllH57Seed14

namespace UniformD91AllH57Seed18
theorem verified : Tree.CheckedEntries (tree.checkEntry gain 9) tree :=
  (.split (.split (.split (.bucket checked0) (.split (.bucket checked1) (.bucket checked2))) (.split (.split (.bucket checked3) (.bucket checked4)) (.split (.bucket checked5) (.bucket checked6)))) (.split (.split (.bucket checked7) (.split (.bucket checked8) (.bucket checked9))) (.split (.split (.bucket checked10) (.bucket checked11)) (.split (.bucket checked12) (.bucket checked13)))))
theorem closed : tree.checkUnsat 217 = true := by decide +kernel
def certificate : CertifiedSeed 9 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 9 (by decide +kernel) verified.all 217 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end UniformD91AllH57Seed18

namespace UniformD91AllH58Seed01
theorem verified : Tree.CheckedEntries (tree.checkEntry gain 8) tree :=
  (.split (.split (.split (.split (.split (.bucket checked0) (.split (.bucket checked1) (.bucket checked2))) (.split (.split (.bucket checked3) (.bucket checked4)) (.split (.bucket checked5) (.bucket checked6)))) (.split (.split (.bucket checked7) (.split (.bucket checked8) (.bucket checked9))) (.split (.split (.bucket checked10) (.bucket checked11)) (.split (.bucket checked12) (.bucket checked13))))) (.split (.split (.split (.bucket checked14) (.split (.bucket checked15) (.bucket checked16))) (.split (.split (.bucket checked17) (.bucket checked18)) (.split (.bucket checked19) (.bucket checked20)))) (.split (.split (.split (.bucket checked21) (.bucket checked22)) (.split (.bucket checked23) (.bucket checked24))) (.split (.split (.bucket checked25) (.bucket checked26)) (.split (.bucket checked27) (.bucket checked28)))))) (.split (.split (.split (.split (.bucket checked29) (.split (.bucket checked30) (.bucket checked31))) (.split (.split (.bucket checked32) (.bucket checked33)) (.split (.bucket checked34) (.bucket checked35)))) (.split (.split (.split (.bucket checked36) (.bucket checked37)) (.split (.bucket checked38) (.bucket checked39))) (.split (.split (.bucket checked40) (.bucket checked41)) (.split (.bucket checked42) (.bucket checked43))))) (.split (.split (.split (.bucket checked44) (.split (.bucket checked45) (.bucket checked46))) (.split (.split (.bucket checked47) (.bucket checked48)) (.split (.bucket checked49) (.bucket checked50)))) (.split (.split (.split (.bucket checked51) (.bucket checked52)) (.split (.bucket checked53) (.bucket checked54))) (.split (.split (.bucket checked55) (.bucket checked56)) (.split (.bucket checked57) (.bucket checked58)))))))
theorem closed : tree.checkUnsat 930 = true := by decide +kernel
def certificate : CertifiedSeed 8 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 8 (by decide +kernel) verified.all 930 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end UniformD91AllH58Seed01

namespace UniformD91AllH58Seed02
theorem verified : Tree.CheckedEntries (tree.checkEntry gain 8) tree :=
  (.split (.split (.split (.split (.split (.bucket checked0) (.bucket checked1)) (.split (.bucket checked2) (.bucket checked3))) (.split (.split (.bucket checked4) (.bucket checked5)) (.split (.bucket checked6) (.bucket checked7)))) (.split (.split (.split (.bucket checked8) (.bucket checked9)) (.split (.bucket checked10) (.bucket checked11))) (.split (.split (.bucket checked12) (.bucket checked13)) (.split (.bucket checked14) (.split (.bucket checked15) (.bucket checked16)))))) (.split (.split (.split (.split (.bucket checked17) (.bucket checked18)) (.split (.bucket checked19) (.bucket checked20))) (.split (.split (.bucket checked21) (.bucket checked22)) (.split (.bucket checked23) (.bucket checked24)))) (.split (.split (.split (.bucket checked25) (.bucket checked26)) (.split (.bucket checked27) (.bucket checked28))) (.split (.split (.bucket checked29) (.bucket checked30)) (.split (.bucket checked31) (.split (.bucket checked32) (.bucket checked33)))))))
theorem closed : tree.checkUnsat 536 = true := by decide +kernel
def certificate : CertifiedSeed 8 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 8 (by decide +kernel) verified.all 536 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end UniformD91AllH58Seed02

namespace UniformD91AllH58Seed04
theorem verified : Tree.CheckedEntries (tree.checkEntry gain 8) tree :=
  (.split (.split (.split (.split (.bucket checked0) (.bucket checked1)) (.split (.bucket checked2) (.bucket checked3))) (.split (.split (.bucket checked4) (.bucket checked5)) (.split (.bucket checked6) (.split (.bucket checked7) (.bucket checked8))))) (.split (.split (.split (.bucket checked9) (.bucket checked10)) (.split (.bucket checked11) (.split (.bucket checked12) (.bucket checked13)))) (.split (.split (.bucket checked14) (.bucket checked15)) (.split (.bucket checked16) (.split (.bucket checked17) (.bucket checked18))))))
theorem closed : tree.checkUnsat 298 = true := by decide +kernel
def certificate : CertifiedSeed 8 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 8 (by decide +kernel) verified.all 298 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end UniformD91AllH58Seed04

namespace UniformD91AllH58Seed05
theorem verified : Tree.CheckedEntries (tree.checkEntry gain 8) tree :=
  (.split (.split (.split (.bucket checked0) (.bucket checked1)) (.split (.bucket checked2) (.split (.bucket checked3) (.bucket checked4)))) (.split (.split (.bucket checked5) (.bucket checked6)) (.split (.bucket checked7) (.split (.bucket checked8) (.bucket checked9)))))
theorem closed : tree.checkUnsat 154 = true := by decide +kernel
def certificate : CertifiedSeed 8 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 8 (by decide +kernel) verified.all 154 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end UniformD91AllH58Seed05

namespace UniformD91AllH58Seed06
theorem verified : Tree.CheckedEntries (tree.checkEntry gain 8) tree :=
  (.split (.split (.bucket checked0) (.split (.bucket checked1) (.bucket checked2))) (.split (.split (.bucket checked3) (.bucket checked4)) (.split (.bucket checked5) (.bucket checked6))))
theorem closed : tree.checkUnsat 103 = true := by decide +kernel
def certificate : CertifiedSeed 8 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 8 (by decide +kernel) verified.all 103 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end UniformD91AllH58Seed06

namespace UniformD91AllH58Seed08
theorem verified : Tree.CheckedEntries (tree.checkEntry gain 8) tree :=
  (.split (.bucket checked0) (.bucket checked1))
theorem closed : tree.checkUnsat 18 = true := by decide +kernel
def certificate : CertifiedSeed 8 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 8 (by decide +kernel) verified.all 18 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end UniformD91AllH58Seed08

namespace UniformD91AllH59Seed01
theorem verified : Tree.CheckedEntries (tree.checkEntry gain 7) tree :=
  (.split (.split (.split (.bucket checked0) (.bucket checked1)) (.split (.bucket checked2) (.bucket checked3))) (.split (.split (.bucket checked4) (.bucket checked5)) (.split (.bucket checked6) (.bucket checked7))))
theorem closed : tree.checkUnsat 117 = true := by decide +kernel
def certificate : CertifiedSeed 7 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 7 (by decide +kernel) verified.all 117 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end UniformD91AllH59Seed01

namespace UniformD91AllH59Seed03
theorem verified : Tree.CheckedEntries (tree.checkEntry gain 7) tree :=
  (.split (.bucket checked0) (.bucket checked1))
theorem closed : tree.checkUnsat 29 = true := by decide +kernel
def certificate : CertifiedSeed 7 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 7 (by decide +kernel) verified.all 29 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end UniformD91AllH59Seed03

namespace UniformD91AllH60Seed04
theorem verified : Tree.CheckedEntries (tree.checkEntry gain 6) tree :=
  (.split (.bucket checked0) (.split (.bucket checked1) (.bucket checked2)))
theorem closed : tree.checkUnsat 43 = true := by decide +kernel
def certificate : CertifiedSeed 6 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 6 (by decide +kernel) verified.all 43 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end UniformD91AllH60Seed04

namespace UniformD91AllH61Seed00
theorem verified : Tree.CheckedEntries (tree.checkEntry gain 5) tree :=
  (.bucket checked0)
theorem closed : tree.checkUnsat 6 = true := by decide +kernel
def certificate : CertifiedSeed 5 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 5 (by decide +kernel) verified.all 6 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end UniformD91AllH61Seed00

end Erdos23SwitchSat
