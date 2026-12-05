import WeightedSwitchPackedTree

namespace Erdos23SwitchSat
open Packed
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace UniformD91AllH58Seed06
def weights : List ℕ := [6,3,2,1,1,1,1,1,1]
def gain (i : Fin 9) : ℕ := weights.get i
def entries0 : List (Entry 9) := [
⟨1,.initial (.triangle 0 1 2)⟩,
⟨2,.initial (.triangle 0 1 3)⟩,
⟨3,.initial (.triangle 0 1 4)⟩,
⟨4,.initial (.triangle 0 1 5)⟩,
⟨5,.initial (.triangle 0 1 6)⟩,
⟨6,.initial (.triangle 0 1 7)⟩,
⟨7,.initial (.triangle 0 1 8)⟩,
⟨8,.initial (.triangle 0 2 3)⟩,
⟨9,.initial (.triangle 0 2 4)⟩,
⟨10,.initial (.triangle 0 2 5)⟩,
⟨11,.initial (.triangle 0 2 6)⟩,
⟨12,.initial (.triangle 0 2 7)⟩,
⟨13,.initial (.triangle 0 2 8)⟩,
⟨14,.initial (.triangle 0 3 4)⟩,
⟨15,.initial (.triangle 0 3 7)⟩,
⟨16,.initial (.triangle 0 3 8)⟩
]
def entries1 : List (Entry 9) := [
⟨17,.initial (.triangle 0 4 5)⟩,
⟨18,.initial (.triangle 0 4 6)⟩,
⟨19,.initial (.triangle 0 4 7)⟩,
⟨20,.initial (.triangle 0 4 8)⟩,
⟨21,.initial (.triangle 0 5 6)⟩,
⟨22,.initial (.triangle 0 5 8)⟩,
⟨23,.initial (.triangle 0 6 7)⟩,
⟨24,.initial (.triangle 0 6 8)⟩,
⟨25,.initial (.triangle 0 7 8)⟩,
⟨26,.initial (.triangle 1 3 8)⟩,
⟨27,.initial (.triangle 1 4 6)⟩,
⟨28,.initial (.triangle 1 4 7)⟩,
⟨29,.initial (.triangle 1 4 8)⟩,
⟨30,.initial (.triangle 1 5 8)⟩,
⟨31,.initial (.triangle 1 6 7)⟩,
⟨32,.initial (.triangle 1 6 8)⟩
]
def entries2 : List (Entry 9) := [
⟨33,.initial (.triangle 1 7 8)⟩,
⟨34,.initial (.triangle 3 4 8)⟩,
⟨35,.initial (.triangle 3 7 8)⟩,
⟨36,.initial (.triangle 4 5 8)⟩,
⟨37,.initial (.triangle 4 7 8)⟩,
⟨38,.initial (.triangle 5 6 8)⟩,
⟨39,.initial (.triangle 5 7 8)⟩,
⟨40,.initial (.switch [0,1] [(0,1)])⟩,
⟨41,.initial (.switch [0,2] [(0,2)])⟩,
⟨42,.initial (.switch [0,1,3] [(0,3),(1,3)])⟩,
⟨43,.initial (.switch [0,1,4] [(0,4),(1,4)])⟩,
⟨44,.initial (.switch [0,1,5] [(0,5),(1,5)])⟩,
⟨45,.initial (.switch [0,1,6] [(0,6),(1,6)])⟩,
⟨46,.initial (.switch [0,1,7] [(0,7),(1,7)])⟩,
⟨47,.initial (.switch [0,1,8] [(0,8),(1,8)])⟩,
⟨48,.initial (.switch [0,3,4] [(0,3),(0,4),(3,4)])⟩
]
def entries3 : List (Entry 9) := [
⟨49,.initial (.switch [0,3,8] [(0,3),(0,8),(3,8)])⟩,
⟨50,.initial (.switch [0,4,5] [(0,4),(0,5),(4,5)])⟩,
⟨51,.initial (.switch [0,4,6] [(0,4),(0,6),(4,6)])⟩,
⟨52,.initial (.switch [0,4,7] [(0,4),(0,7),(4,7)])⟩,
⟨53,.initial (.switch [0,4,8] [(0,4),(0,8),(4,8)])⟩,
⟨54,.initial (.switch [0,5,6] [(0,5),(0,6),(5,6)])⟩,
⟨55,.initial (.switch [0,5,8] [(0,5),(0,8),(5,8)])⟩,
⟨56,.initial (.switch [0,6,7] [(0,6),(0,7),(6,7)])⟩,
⟨57,.initial (.switch [0,6,8] [(0,6),(0,8),(6,8)])⟩,
⟨58,.initial (.switch [0,7,8] [(0,7),(0,8),(7,8)])⟩,
⟨59,.initial (.switch [1,2,3,4,7] [(1,2),(1,3),(1,4),(1,7),(2,3),(2,4),(2,7),(3,4),(3,7),(4,7)])⟩,
⟨60,.initial (.switch [1,2,4,5,6] [(1,2),(1,4),(1,5),(1,6),(2,4),(2,5),(2,6),(4,5),(4,6),(5,6)])⟩,
⟨61,.initial (.switch [1,2,4,5,7] [(1,2),(1,4),(1,5),(1,7),(2,4),(2,5),(2,7),(4,5),(4,7),(5,7)])⟩,
⟨62,.initial (.switch [1,2,4,6,7] [(1,2),(1,4),(1,6),(1,7),(2,4),(2,6),(2,7),(4,6),(4,7),(6,7)])⟩,
⟨63,.initial (.switch [1,2,4,6,8] [(1,2),(1,4),(1,6),(1,8),(2,4),(2,6),(2,8),(4,6),(4,8),(6,8)])⟩,
⟨64,.initial (.switch [1,2,4,7,8] [(1,2),(1,4),(1,7),(1,8),(2,4),(2,7),(2,8),(4,7),(4,8),(7,8)])⟩
]
def entries4 : List (Entry 9) := [
⟨65,.initial (.switch [1,2,6,7,8] [(1,2),(1,6),(1,7),(1,8),(2,6),(2,7),(2,8),(6,7),(6,8),(7,8)])⟩,
⟨66,.derived ⟨0,262144⟩ [.unit 41 2 true,.unit 40 1 true,.conflict 1]⟩,
⟨67,.derived ⟨2361223774484313931776,0⟩ [.unit 66 18 false,.conflict 59]⟩,
⟨68,.derived ⟨77373023342767824341827584,0⟩ [.unit 66 18 false,.conflict 60]⟩,
⟨69,.derived ⟨154745456389725083816427520,0⟩ [.unit 66 18 false,.conflict 61]⟩,
⟨70,.derived ⟨10141204805367610075019226382336,0⟩ [.unit 66 18 false,.conflict 62]⟩,
⟨71,.derived ⟨20282409609554628528977438834688,0⟩ [.unit 66 18 false,.conflict 63]⟩,
⟨72,.derived ⟨1329227995784922956453533082761297920,0⟩ [.unit 66 18 false,.conflict 64]⟩,
⟨73,.derived ⟨1329258419399321350409444905331982336,0⟩ [.unit 66 18 false,.conflict 65]⟩,
⟨74,.derived ⟨652835028992,1329227995784920595342347523980263424⟩ [.unit 35 55 false,.unit 34 52 false,.unit 37 71 false,.unit 26 19 false,.unit 29 20 false,.unit 33 23 false,.conflict 67]⟩,
⟨75,.derived ⟨0,4722438540463683141888⟩ [.unit 34 52 false,.unit 16 3 false,.unit 20 4 false,.conflict 48]⟩,
⟨76,.derived ⟨0,1329227995784920595342347523963486208⟩ [.unit 41 2 true,.unit 75 8 false,.unit 47 24 true,.unit 26 19 false,.unit 29 20 false,.unit 33 23 false,.unit 42 3 true,.unit 43 4 true,.unit 46 7 true,.unit 8 35 false,.unit 9 36 false,.unit 12 39 false,.conflict 74]⟩,
⟨77,.derived ⟨0,1329227995784920595270289929942335488⟩ [.unit 40 1 true,.unit 41 2 true,.unit 76 56 false,.unit 37 71 false,.unit 29 20 false,.unit 33 23 false,.unit 7 8 false,.unit 43 4 true,.unit 46 7 true,.unit 49 3 true,.unit 9 36 false,.unit 14 52 false,.unit 12 39 false,.unit 15 55 false,.unit 2 19 false,.unit 8 35 false,.conflict 67]⟩,
⟨78,.derived ⟨0,1329227996094405605091634998650339328⟩ [.unit 36 69 false,.unit 77 24 false,.unit 47 8 true,.unit 20 4 false,.unit 22 5 false,.conflict 50]⟩,
⟨79,.derived ⟨0,20282719088661491769015976067328⟩ [.unit 38 86 false,.unit 22 5 false,.unit 24 6 false,.conflict 54]⟩,
⟨80,.derived ⟨0,1329248278504004534395576076256411648⟩ [.unit 40 1 true,.unit 41 2 true,.unit 39 87 false,.unit 78 72 false,.unit 79 8 false,.unit 47 24 true,.unit 53 4 true,.unit 30 21 false,.unit 33 23 false,.unit 3 20 false,.unit 9 36 false,.unit 44 5 true,.unit 46 7 true,.unit 10 37 false,.unit 17 69 false,.unit 12 39 false,.unit 19 71 false,.conflict 69]⟩
]
def entries5 : List (Entry 9) := [
⟨81,.derived ⟨0,1329248278194519524574231007548407808⟩ [.unit 40 1 true,.unit 41 2 true,.unit 80 88 false,.unit 32 22 false,.unit 7 8 false,.unit 77 72 false,.unit 45 6 true,.unit 53 4 true,.unit 55 5 true,.unit 11 38 false,.unit 18 70 false,.unit 21 86 false,.unit 3 20 false,.unit 9 36 false,.unit 4 21 false,.unit 10 37 false,.unit 17 69 false,.conflict 68]⟩,
⟨82,.derived ⟨0,1329227995784915872903807060297121792⟩ [.unit 41 2 true,.unit 40 1 true,.unit 33 23 false,.unit 7 8 false,.unit 77 72 false,.unit 81 104 false,.unit 46 7 true,.unit 53 4 true,.unit 57 6 true,.unit 12 39 false,.unit 19 71 false,.unit 23 103 false,.unit 3 20 false,.unit 9 36 false,.unit 18 70 false,.unit 5 22 false,.unit 11 38 false,.conflict 70]⟩,
⟨83,.derived ⟨20282409608374036906816913276928,80⟩ [.unit 40 1 true,.unit 41 2 true,.unit 9 36 false,.unit 3 20 false,.unit 47 8 true,.unit 13 40 false,.unit 5 22 false,.unit 11 38 false,.unit 18 70 false,.conflict 71]⟩,
⟨84,.derived ⟨192,0⟩ [.unit 46 23 true,.unit 45 22 true,.unit 56 103 true,.conflict 31]⟩,
⟨85,.derived ⟨144,0⟩ [.unit 46 23 true,.unit 43 20 true,.unit 52 71 true,.conflict 28]⟩,
⟨86,.derived ⟨0,1329227995784915872903807060280344576⟩ [.unit 82 24 false,.unit 47 8 true,.unit 25 7 false,.unit 84 6 true,.unit 24 104 false,.unit 85 4 true,.unit 20 72 false,.conflict 83]⟩,
⟨87,.derived ⟨4722366482869661990912,144⟩ [.unit 40 1 true,.unit 41 2 true,.unit 86 120 false,.unit 9 36 false,.unit 3 20 false,.unit 47 8 true,.unit 13 40 false,.unit 6 23 false,.unit 12 39 false,.unit 19 71 false,.conflict 72]⟩,
⟨88,.derived ⟨4722366482869661990912,16⟩ [.unit 47 8 true,.unit 87 7 false,.unit 84 6 true,.unit 24 104 false,.conflict 83]⟩,
⟨89,.derived ⟨16777216,192⟩ [.unit 40 1 true,.unit 41 2 true,.unit 86 120 false,.unit 12 39 false,.unit 6 23 false,.unit 47 8 true,.unit 13 40 false,.unit 5 22 false,.unit 11 38 false,.unit 24 104 false,.unit 23 103 false,.conflict 73]⟩,
⟨90,.derived ⟨16777232,0⟩ [.unit 43 20 true,.unit 85 7 true,.unit 89 6 false,.unit 45 22 true,.unit 51 70 true,.conflict 27]⟩,
⟨91,.derived ⟨16777216,0⟩ [.unit 47 8 true,.unit 90 4 true,.unit 20 72 false,.conflict 88]⟩,
⟨92,.derived ⟨0,256⟩ [.unit 91 24 true,.unit 40 1 true,.conflict 7]⟩,
⟨93,.derived ⟨128,0⟩ [.unit 92 8 false,.unit 86 120 false,.conflict 58]⟩,
⟨94,.derived ⟨0,8388608⟩ [.unit 93 7 true,.unit 40 1 true,.conflict 6]⟩,
⟨95,.derived ⟨0,549755813888⟩ [.unit 93 7 true,.unit 41 2 true,.conflict 12]⟩,
⟨96,.derived ⟨64,0⟩ [.unit 92 8 false,.unit 91 24 true,.unit 45 22 true,.unit 57 104 true,.conflict 32]⟩
]
def entries6 : List (Entry 9) := [
⟨97,.derived ⟨0,4194304⟩ [.unit 96 6 true,.unit 40 1 true,.conflict 5]⟩,
⟨98,.derived ⟨0,274877906944⟩ [.unit 96 6 true,.unit 41 2 true,.conflict 11]⟩,
⟨99,.derived ⟨0,10141204801825835211973625643008⟩ [.unit 96 6 true,.unit 93 7 true,.conflict 23]⟩,
⟨100,.derived ⟨0,16⟩ [.unit 40 1 true,.unit 41 2 true,.unit 93 7 true,.unit 96 6 true,.unit 99 103 false,.unit 95 39 false,.unit 94 23 false,.unit 97 22 false,.unit 98 38 false,.unit 3 20 false,.unit 9 36 false,.unit 19 71 false,.unit 18 70 false,.conflict 70]⟩,
⟨101,.derived ⟨1048576,0⟩ [.unit 100 4 false,.conflict 43]⟩,
⟨102,.derived ⟨4722366482869645213696,0⟩ [.unit 100 4 false,.unit 92 8 false,.conflict 53]⟩,
⟨103,.derived ⟨0,0⟩ [.unit 101 20 true,.unit 102 72 true,.unit 91 24 true,.conflict 29]⟩
]
def tree : Tree 9 := (.split 49 (.split 17 (.bucket entries0) (.split 33 (.bucket entries1) (.bucket entries2))) (.split 81 (.split 65 (.bucket entries3) (.bucket entries4)) (.split 97 (.bucket entries5) (.bucket entries6))))
theorem checked0 : entries0.all (tree.checkEntry gain 8) = true := by decide +kernel
theorem checked1 : entries1.all (tree.checkEntry gain 8) = true := by decide +kernel
theorem checked2 : entries2.all (tree.checkEntry gain 8) = true := by decide +kernel
theorem checked3 : entries3.all (tree.checkEntry gain 8) = true := by decide +kernel
theorem checked4 : entries4.all (tree.checkEntry gain 8) = true := by decide +kernel
theorem checked5 : entries5.all (tree.checkEntry gain 8) = true := by decide +kernel
theorem checked6 : entries6.all (tree.checkEntry gain 8) = true := by decide +kernel
end UniformD91AllH58Seed06
end Erdos23SwitchSat
