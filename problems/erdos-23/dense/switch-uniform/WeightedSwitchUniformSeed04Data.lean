import WeightedSwitchPackedTree

namespace Erdos23SwitchSat
open Packed
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace UniformD9FiveH57Seed20
def weights : List ℕ := [4,4,3,2,2,2,1,1,1]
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
⟨15,.initial (.triangle 0 3 5)⟩,
⟨16,.initial (.triangle 0 3 6)⟩
]
def entries1 : List (Entry 9) := [
⟨17,.initial (.triangle 0 3 7)⟩,
⟨18,.initial (.triangle 0 3 8)⟩,
⟨19,.initial (.triangle 0 4 5)⟩,
⟨20,.initial (.triangle 0 4 6)⟩,
⟨21,.initial (.triangle 0 4 7)⟩,
⟨22,.initial (.triangle 0 4 8)⟩,
⟨23,.initial (.triangle 0 5 6)⟩,
⟨24,.initial (.triangle 0 5 7)⟩,
⟨25,.initial (.triangle 0 5 8)⟩,
⟨26,.initial (.triangle 0 6 7)⟩,
⟨27,.initial (.triangle 0 6 8)⟩,
⟨28,.initial (.triangle 0 7 8)⟩,
⟨29,.initial (.triangle 1 2 3)⟩,
⟨30,.initial (.triangle 1 2 4)⟩,
⟨31,.initial (.triangle 1 2 5)⟩,
⟨32,.initial (.triangle 1 2 6)⟩
]
def entries2 : List (Entry 9) := [
⟨33,.initial (.triangle 1 2 7)⟩,
⟨34,.initial (.triangle 1 2 8)⟩,
⟨35,.initial (.triangle 1 3 4)⟩,
⟨36,.initial (.triangle 1 3 5)⟩,
⟨37,.initial (.triangle 1 3 6)⟩,
⟨38,.initial (.triangle 1 3 7)⟩,
⟨39,.initial (.triangle 1 3 8)⟩,
⟨40,.initial (.triangle 1 4 5)⟩,
⟨41,.initial (.triangle 1 4 6)⟩,
⟨42,.initial (.triangle 1 4 7)⟩,
⟨43,.initial (.triangle 1 4 8)⟩,
⟨44,.initial (.triangle 1 5 6)⟩,
⟨45,.initial (.triangle 1 5 7)⟩,
⟨46,.initial (.triangle 1 5 8)⟩,
⟨47,.initial (.triangle 1 6 7)⟩,
⟨48,.initial (.triangle 1 6 8)⟩
]
def entries3 : List (Entry 9) := [
⟨49,.initial (.triangle 1 7 8)⟩,
⟨50,.initial (.triangle 2 3 4)⟩,
⟨51,.initial (.triangle 2 3 5)⟩,
⟨52,.initial (.triangle 2 3 6)⟩,
⟨53,.initial (.triangle 2 3 7)⟩,
⟨54,.initial (.triangle 2 3 8)⟩,
⟨55,.initial (.triangle 2 4 5)⟩,
⟨56,.initial (.triangle 2 4 6)⟩,
⟨57,.initial (.triangle 2 4 7)⟩,
⟨58,.initial (.triangle 2 4 8)⟩,
⟨59,.initial (.triangle 2 5 6)⟩,
⟨60,.initial (.triangle 2 5 7)⟩,
⟨61,.initial (.triangle 2 5 8)⟩,
⟨62,.initial (.triangle 3 4 6)⟩,
⟨63,.initial (.triangle 3 4 7)⟩,
⟨64,.initial (.triangle 3 4 8)⟩
]
def entries4 : List (Entry 9) := [
⟨65,.initial (.triangle 3 5 6)⟩,
⟨66,.initial (.triangle 3 5 7)⟩,
⟨67,.initial (.triangle 3 5 8)⟩,
⟨68,.initial (.triangle 3 6 7)⟩,
⟨69,.initial (.triangle 3 6 8)⟩,
⟨70,.initial (.triangle 3 7 8)⟩,
⟨71,.initial (.triangle 4 5 6)⟩,
⟨72,.initial (.triangle 4 5 7)⟩,
⟨73,.initial (.triangle 4 5 8)⟩,
⟨74,.initial (.triangle 4 6 7)⟩,
⟨75,.initial (.triangle 4 6 8)⟩,
⟨76,.initial (.triangle 4 7 8)⟩,
⟨77,.initial (.triangle 5 6 7)⟩,
⟨78,.initial (.triangle 5 6 8)⟩,
⟨79,.initial (.triangle 5 7 8)⟩,
⟨80,.initial (.triangle 6 7 8)⟩
]
def entries5 : List (Entry 9) := [
⟨81,.initial (.switch [0,1,2] [(0,1),(0,2)])⟩,
⟨82,.initial (.switch [0,1,2] [(0,1),(1,2)])⟩,
⟨83,.initial (.switch [0,1,2] [(0,2),(1,2)])⟩,
⟨84,.initial (.switch [0,1,3] [(0,1),(0,3),(1,3)])⟩,
⟨85,.initial (.switch [0,1,4] [(0,1),(0,4),(1,4)])⟩,
⟨86,.initial (.switch [0,1,5] [(0,1),(0,5),(1,5)])⟩,
⟨87,.initial (.switch [0,1,6] [(0,1),(0,6),(1,6)])⟩,
⟨88,.initial (.switch [0,1,7] [(0,1),(0,7),(1,7)])⟩,
⟨89,.initial (.switch [0,1,8] [(0,1),(0,8),(1,8)])⟩,
⟨90,.initial (.switch [0,2,3] [(0,2),(0,3),(2,3)])⟩,
⟨91,.initial (.switch [0,2,4] [(0,2),(0,4),(2,4)])⟩,
⟨92,.initial (.switch [0,2,5] [(0,2),(0,5),(2,5)])⟩,
⟨93,.initial (.switch [1,2,3] [(1,2),(1,3),(2,3)])⟩,
⟨94,.initial (.switch [1,2,4] [(1,2),(1,4),(2,4)])⟩,
⟨95,.initial (.switch [1,2,5] [(1,2),(1,5),(2,5)])⟩,
⟨96,.initial (.switch [0,1,3,4] [(0,3),(0,4),(1,3),(1,4),(3,4)])⟩
]
def entries6 : List (Entry 9) := [
⟨97,.initial (.switch [0,1,3,5] [(0,3),(0,5),(1,3),(1,5),(3,5)])⟩,
⟨98,.initial (.switch [0,1,3,6] [(0,3),(0,6),(1,3),(1,6),(3,6)])⟩,
⟨99,.initial (.switch [0,1,3,7] [(0,3),(0,7),(1,3),(1,7),(3,7)])⟩,
⟨100,.initial (.switch [0,1,3,8] [(0,3),(0,8),(1,3),(1,8),(3,8)])⟩,
⟨101,.initial (.switch [0,1,4,5] [(0,4),(0,5),(1,4),(1,5),(4,5)])⟩,
⟨102,.initial (.switch [0,1,4,6] [(0,4),(0,6),(1,4),(1,6),(4,6)])⟩,
⟨103,.initial (.switch [0,1,4,7] [(0,4),(0,7),(1,4),(1,7),(4,7)])⟩,
⟨104,.initial (.switch [0,1,4,8] [(0,4),(0,8),(1,4),(1,8),(4,8)])⟩,
⟨105,.initial (.switch [0,1,5,6] [(0,5),(0,6),(1,5),(1,6),(5,6)])⟩,
⟨106,.initial (.switch [0,1,5,7] [(0,5),(0,7),(1,5),(1,7),(5,7)])⟩,
⟨107,.initial (.switch [0,1,5,8] [(0,5),(0,8),(1,5),(1,8),(5,8)])⟩,
⟨108,.initial (.switch [0,2,3,4] [(0,3),(0,4),(2,3),(2,4),(3,4)])⟩,
⟨109,.initial (.switch [0,2,3,5] [(0,3),(0,5),(2,3),(2,5),(3,5)])⟩,
⟨110,.initial (.switch [0,2,4,5] [(0,4),(0,5),(2,4),(2,5),(4,5)])⟩,
⟨111,.initial (.switch [0,2,6,7] [(0,2),(0,6),(0,7),(2,6),(2,7),(6,7)])⟩,
⟨112,.initial (.switch [0,2,6,8] [(0,2),(0,6),(0,8),(2,6),(2,8),(6,8)])⟩
]
def entries7 : List (Entry 9) := [
⟨113,.initial (.switch [0,2,7,8] [(0,2),(0,7),(0,8),(2,7),(2,8),(7,8)])⟩,
⟨114,.initial (.switch [0,3,4,5] [(0,3),(0,4),(0,5),(3,4),(3,5),(4,5)])⟩,
⟨115,.initial (.switch [0,3,4,6] [(0,3),(0,4),(0,6),(3,4),(3,6),(4,6)])⟩,
⟨116,.initial (.switch [0,3,4,7] [(0,3),(0,4),(0,7),(3,4),(3,7),(4,7)])⟩,
⟨117,.initial (.switch [0,3,4,8] [(0,3),(0,4),(0,8),(3,4),(3,8),(4,8)])⟩,
⟨118,.initial (.switch [0,3,5,6] [(0,3),(0,5),(0,6),(3,5),(3,6),(5,6)])⟩,
⟨119,.initial (.switch [0,3,5,7] [(0,3),(0,5),(0,7),(3,5),(3,7),(5,7)])⟩,
⟨120,.initial (.switch [0,3,5,8] [(0,3),(0,5),(0,8),(3,5),(3,8),(5,8)])⟩,
⟨121,.initial (.switch [0,4,5,6] [(0,4),(0,5),(0,6),(4,5),(4,6),(5,6)])⟩,
⟨122,.initial (.switch [0,4,5,7] [(0,4),(0,5),(0,7),(4,5),(4,7),(5,7)])⟩,
⟨123,.initial (.switch [0,4,5,8] [(0,4),(0,5),(0,8),(4,5),(4,8),(5,8)])⟩,
⟨124,.initial (.switch [1,2,3,4] [(1,2),(1,4),(2,3),(2,4),(3,4)])⟩,
⟨125,.initial (.switch [1,2,3,4] [(1,3),(1,4),(2,3),(2,4),(3,4)])⟩,
⟨126,.initial (.switch [1,2,3,5] [(1,3),(1,5),(2,3),(2,5),(3,5)])⟩,
⟨127,.initial (.switch [1,2,4,5] [(1,4),(1,5),(2,4),(2,5),(4,5)])⟩,
⟨128,.initial (.switch [1,2,6,7] [(1,2),(1,6),(1,7),(2,6),(2,7),(6,7)])⟩
]
def entries8 : List (Entry 9) := [
⟨129,.initial (.switch [1,2,6,8] [(1,2),(1,6),(1,8),(2,6),(2,8),(6,8)])⟩,
⟨130,.initial (.switch [1,2,7,8] [(1,2),(1,7),(1,8),(2,7),(2,8),(7,8)])⟩,
⟨131,.initial (.switch [1,3,4,5] [(1,3),(1,4),(1,5),(3,4),(3,5),(4,5)])⟩,
⟨132,.initial (.switch [1,3,4,6] [(1,3),(1,4),(1,6),(3,4),(3,6),(4,6)])⟩,
⟨133,.initial (.switch [1,3,4,7] [(1,3),(1,4),(1,7),(3,4),(3,7),(4,7)])⟩,
⟨134,.initial (.switch [1,3,4,8] [(1,3),(1,4),(1,8),(3,4),(3,8),(4,8)])⟩,
⟨135,.initial (.switch [1,3,5,6] [(1,3),(1,5),(1,6),(3,5),(3,6),(5,6)])⟩,
⟨136,.initial (.switch [1,3,5,7] [(1,3),(1,5),(1,7),(3,5),(3,7),(5,7)])⟩,
⟨137,.initial (.switch [1,3,5,8] [(1,3),(1,5),(1,8),(3,5),(3,8),(5,8)])⟩,
⟨138,.initial (.switch [1,4,5,6] [(1,4),(1,5),(1,6),(4,5),(4,6),(5,6)])⟩,
⟨139,.initial (.switch [1,4,5,7] [(1,4),(1,5),(1,7),(4,5),(4,7),(5,7)])⟩,
⟨140,.initial (.switch [1,4,5,8] [(1,4),(1,5),(1,8),(4,5),(4,8),(5,8)])⟩,
⟨141,.initial (.switch [2,3,4,5] [(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)])⟩,
⟨142,.initial (.switch [0,1,2,6,8] [(0,2),(0,6),(0,8),(1,6),(1,8),(2,6),(2,8),(6,8)])⟩,
⟨143,.initial (.switch [0,1,2,7,8] [(0,2),(0,7),(0,8),(1,7),(1,8),(2,7),(2,8),(7,8)])⟩,
⟨144,.initial (.switch [0,2,3,6,8] [(0,2),(0,6),(0,8),(2,3),(2,6),(2,8),(3,6),(3,8),(6,8)])⟩
]
def entries9 : List (Entry 9) := [
⟨145,.initial (.switch [0,2,4,6,7] [(0,2),(0,6),(0,7),(2,4),(2,6),(2,7),(4,6),(4,7),(6,7)])⟩,
⟨146,.initial (.switch [0,2,5,6,7] [(0,2),(0,6),(0,7),(2,5),(2,6),(2,7),(5,6),(5,7),(6,7)])⟩,
⟨147,.initial (.switch [0,2,5,6,8] [(0,2),(0,6),(0,8),(2,5),(2,6),(2,8),(5,6),(5,8),(6,8)])⟩,
⟨148,.initial (.switch [0,2,5,7,8] [(0,5),(0,7),(0,8),(2,5),(2,7),(2,8),(5,7),(5,8),(7,8)])⟩,
⟨149,.initial (.switch [1,2,3,6,7] [(1,3),(1,6),(1,7),(2,3),(2,6),(2,7),(3,6),(3,7),(6,7)])⟩,
⟨150,.initial (.switch [1,2,3,6,8] [(1,3),(1,6),(1,8),(2,3),(2,6),(2,8),(3,6),(3,8),(6,8)])⟩,
⟨151,.initial (.switch [1,2,3,7,8] [(1,3),(1,7),(1,8),(2,3),(2,7),(2,8),(3,7),(3,8),(7,8)])⟩,
⟨152,.initial (.switch [1,2,4,6,8] [(1,4),(1,6),(1,8),(2,4),(2,6),(2,8),(4,6),(4,8),(6,8)])⟩,
⟨153,.initial (.switch [1,2,4,7,8] [(1,4),(1,7),(1,8),(2,4),(2,7),(2,8),(4,7),(4,8),(7,8)])⟩,
⟨154,.initial (.switch [1,2,5,6,7] [(1,5),(1,6),(1,7),(2,5),(2,6),(2,7),(5,6),(5,7),(6,7)])⟩,
⟨155,.initial (.switch [1,2,5,6,8] [(1,5),(1,6),(1,8),(2,5),(2,6),(2,8),(5,6),(5,8),(6,8)])⟩,
⟨156,.initial (.switch [1,2,5,7,8] [(1,5),(1,7),(1,8),(2,5),(2,7),(2,8),(5,7),(5,8),(7,8)])⟩,
⟨157,.initial (.switch [2,3,4,6,7] [(2,3),(2,4),(2,6),(2,7),(3,4),(3,6),(3,7),(4,6),(4,7),(6,7)])⟩,
⟨158,.initial (.switch [2,3,4,6,8] [(2,3),(2,4),(2,6),(2,8),(3,4),(3,6),(3,8),(4,6),(4,8),(6,8)])⟩,
⟨159,.initial (.switch [2,3,4,7,8] [(2,3),(2,4),(2,7),(2,8),(3,4),(3,7),(3,8),(4,7),(4,8),(7,8)])⟩,
⟨160,.initial (.switch [2,3,5,6,7] [(2,3),(2,5),(2,6),(2,7),(3,5),(3,6),(3,7),(5,6),(5,7),(6,7)])⟩
]
def entries10 : List (Entry 9) := [
⟨161,.initial (.switch [2,3,5,6,8] [(2,3),(2,5),(2,6),(2,8),(3,5),(3,6),(3,8),(5,6),(5,8),(6,8)])⟩,
⟨162,.initial (.switch [2,3,5,7,8] [(2,3),(2,5),(2,7),(2,8),(3,5),(3,7),(3,8),(5,7),(5,8),(7,8)])⟩,
⟨163,.initial (.switch [2,4,5,6,7] [(2,4),(2,5),(2,6),(2,7),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)])⟩,
⟨164,.initial (.switch [2,4,5,6,8] [(2,4),(2,5),(2,6),(2,8),(4,5),(4,6),(4,8),(5,6),(5,8),(6,8)])⟩,
⟨165,.initial (.switch [2,4,5,7,8] [(2,4),(2,5),(2,7),(2,8),(4,5),(4,7),(4,8),(5,7),(5,8),(7,8)])⟩,
⟨166,.derived ⟨590309321226310385664,34359738368⟩ [.unit 94 18 true,.unit 131 19 true,.conflict 29]⟩,
⟨167,.derived ⟨590309321157587763200,171800264704⟩ [.unit 29 18 false,.unit 82 1 true,.unit 83 2 true,.unit 3 4 false,.unit 2 3 false,.unit 10 5 false,.conflict 114]⟩,
⟨168,.derived ⟨590309321157588025344,171799740416⟩ [.unit 82 1 true,.unit 83 2 true,.unit 3 4 false,.unit 8 3 false,.unit 10 5 false,.conflict 114]⟩,
⟨169,.derived ⟨68719476736,1310722⟩ [.unit 1 2 false,.unit 3 4 false,.conflict 91]⟩,
⟨170,.derived ⟨590309321226307239936,171799740416⟩ [.unit 167 19 false,.unit 168 18 true,.unit 169 1 false,.unit 81 2 true,.unit 84 3 true,.conflict 8]⟩,
⟨171,.derived ⟨590309321226307239936,171798691840⟩ [.unit 170 20 false,.unit 94 18 true,.unit 166 21 true,.conflict 31]⟩,
⟨172,.derived ⟨590309321157587763200,240520265728⟩ [.unit 31 18 false,.unit 82 1 true,.unit 83 2 true,.unit 4 5 false,.unit 8 3 false,.unit 9 4 false,.conflict 114]⟩,
⟨173,.derived ⟨590309321157587763200,240518168580⟩ [.unit 8 3 false,.unit 9 4 false,.unit 10 5 false,.conflict 114]⟩,
⟨174,.derived ⟨590309321157587763200,240518168576⟩ [.unit 172 21 false,.unit 173 2 false,.unit 83 18 true,.unit 29 19 false,.unit 30 20 false,.conflict 131]⟩,
⟨175,.derived ⟨137438953476,2097152⟩ [.unit 81 1 true,.unit 92 5 true,.conflict 4]⟩,
⟨176,.derived ⟨590309321157587763200,103079477248⟩ [.unit 174 37 false,.unit 29 19 false,.unit 30 20 false,.unit 131 21 true,.unit 175 2 true,.unit 1 1 false,.unit 8 3 false,.conflict 84]⟩
]
def entries11 : List (Entry 9) := [
⟨177,.derived ⟨590309321157587763200,103079215104⟩ [.unit 174 37 false,.unit 176 18 false,.unit 82 1 true,.unit 83 2 true,.unit 95 21 true,.unit 4 5 false,.unit 8 3 false,.unit 9 4 false,.conflict 114]⟩,
⟨178,.derived ⟨590295810564864081924,0⟩ [.unit 81 1 true,.unit 83 18 true,.unit 175 21 false,.unit 169 20 false,.conflict 127]⟩,
⟨179,.derived ⟨137438953472,38⟩ [.unit 1 18 false,.unit 4 21 false,.conflict 95]⟩,
⟨180,.derived ⟨18,68719476736⟩ [.unit 82 18 true,.unit 85 20 true,.conflict 30]⟩,
⟨181,.derived ⟨9007371053432832,68719476740⟩ [.unit 9 4 false,.unit 180 1 true,.unit 1 18 false,.unit 179 5 false,.unit 93 19 true,.unit 109 3 true,.conflict 2]⟩,
⟨182,.derived ⟨9007371053432832,68719476736⟩ [.unit 181 2 false,.unit 81 1 true,.unit 175 21 false,.unit 90 3 true,.unit 126 19 true,.conflict 2]⟩,
⟨183,.derived ⟨590309321157587763204,68719476736⟩ [.unit 177 35 false,.unit 182 37 true,.unit 81 1 true,.unit 83 18 true,.unit 90 3 true,.unit 31 21 false,.unit 30 20 false,.unit 2 19 false,.conflict 131]⟩,
⟨184,.derived ⟨4503702706585600,6⟩ [.unit 1 18 false,.unit 93 19 true,.unit 124 20 true,.unit 2 3 false,.unit 3 4 false,.conflict 108]⟩,
⟨185,.derived ⟨590309321295026716676,0⟩ [.unit 178 36 true,.conflict 183]⟩,
⟨186,.derived ⟨590309321295026716672,68719476736⟩ [.unit 177 35 false,.conflict 182]⟩,
⟨187,.derived ⟨590295810564864081920,6⟩ [.unit 1 18 false,.unit 179 5 false,.unit 94 20 true,.unit 110 4 true,.conflict 3]⟩,
⟨188,.derived ⟨590309321295026716672,0⟩ [.unit 185 2 true,.unit 186 36 false,.unit 141 35 true,.unit 8 3 false,.unit 187 1 false,.unit 82 18 true,.unit 84 19 true,.conflict 29]⟩,
⟨189,.derived ⟨4503702706585600,137438953476⟩ [.unit 10 5 false,.unit 184 1 false,.unit 82 18 true,.unit 86 21 true,.conflict 31]⟩,
⟨190,.derived ⟨4503702706585600,137438953472⟩ [.unit 189 2 false,.unit 81 1 true,.unit 83 18 true,.unit 90 3 true,.unit 169 20 false,.unit 2 19 false,.conflict 125]⟩,
⟨191,.derived ⟨103079215108,4503599627370496⟩ [.unit 91 4 true,.unit 90 3 true,.conflict 14]⟩,
⟨192,.derived ⟨171798691844,9007199254740992⟩ [.unit 92 5 true,.unit 90 3 true,.conflict 15]⟩
]
def entries12 : List (Entry 9) := [
⟨193,.derived ⟨171798691840,68719476736⟩ [.unit 182 53 true,.unit 192 2 true,.unit 9 4 false,.unit 180 1 true,.unit 1 18 false,.unit 95 21 true,.unit 93 19 true,.conflict 36]⟩,
⟨194,.derived ⟨206158692352,4⟩ [.unit 82 1 true,.unit 95 21 true,.unit 94 20 true,.unit 187 69 true,.conflict 40]⟩,
⟨195,.derived ⟨206158430212,0⟩ [.unit 92 5 true,.unit 178 69 true,.unit 91 4 true,.conflict 19]⟩,
⟨196,.derived ⟨10141204801825835212248503550020,8388610⟩ [.unit 83 18 true,.unit 33 39 false,.unit 6 7 false,.conflict 111]⟩,
⟨197,.derived ⟨0,38⟩ [.unit 10 37 false,.conflict 179]⟩,
⟨198,.derived ⟨20282409603651670425046762914052,4194306⟩ [.unit 83 18 true,.unit 32 38 false,.unit 5 6 false,.conflict 112]⟩,
⟨199,.derived ⟨4,309485009821346168236408832⟩ [.unit 83 18 true,.unit 61 37 false,.unit 34 24 false,.unit 195 36 true,.unit 193 35 true,.unit 30 20 false,.unit 58 72 false,.unit 50 52 false,.unit 29 19 false,.unit 54 56 false,.conflict 134]⟩,
⟨200,.derived ⟨10141204801825835211973625643012,12582914⟩ [.unit 83 18 true,.unit 32 38 false,.unit 5 6 false,.conflict 196]⟩,
⟨201,.derived ⟨309485600117155427433578496,274⟩ [.unit 7 24 false,.unit 22 72 false,.conflict 140]⟩,
⟨202,.derived ⟨154742504910672603092353028,162⟩ [.unit 83 18 true,.unit 91 4 true,.unit 169 20 false,.unit 19 69 false,.unit 21 71 false,.conflict 139]⟩,
⟨203,.derived ⟨4,2097152⟩ [.unit 83 18 true,.unit 175 37 true,.conflict 31]⟩,
⟨204,.derived ⟨4,12582914⟩ [.unit 47 103 false,.conflict 200]⟩,
⟨205,.derived ⟨7340032,112⟩ [.unit 19 69 false,.unit 23 86 false,.unit 20 70 false,.conflict 138]⟩,
⟨206,.derived ⟨103079215108,0⟩ [.unit 195 37 true,.unit 191 52 false,.conflict 190]⟩,
⟨207,.derived ⟨309485009821345068741558276,4722366483969156841472⟩ [.unit 203 21 false,.unit 83 18 true,.unit 58 36 false,.unit 195 37 true,.unit 206 35 true,.unit 51 53 false,.unit 29 19 false,.unit 54 56 false,.conflict 137]⟩,
⟨208,.derived ⟨309485009821345137463132160,4722438540635481833488⟩ [.unit 51 53 false,.unit 22 8 false,.unit 64 52 false,.unit 107 5 true,.unit 171 69 true,.conflict 19]⟩
]
def entries13 : List (Entry 9) := [
⟨209,.derived ⟨309485009821345137461035012,137438953472⟩ [.unit 203 21 false,.unit 83 18 true,.unit 81 1 true,.unit 91 4 true,.unit 169 20 false,.unit 206 35 true,.unit 51 53 false,.unit 29 19 false,.unit 137 56 true,.unit 208 72 false,.unit 140 69 true,.unit 19 5 false,.unit 107 8 true,.unit 97 3 true,.conflict 18]⟩,
⟨210,.derived ⟨4,240518168576⟩ [.unit 55 69 false,.unit 51 53 false,.unit 50 52 false,.conflict 183]⟩,
⟨211,.derived ⟨309485009830352267996299268,137438953472⟩ [.unit 81 1 true,.unit 209 36 true,.unit 210 35 false,.unit 90 3 true,.unit 2 19 false,.unit 83 18 true,.unit 30 20 false,.unit 203 21 false,.unit 55 69 false,.unit 140 72 true,.unit 183 52 true,.unit 137 56 true,.conflict 64]⟩,
⟨212,.derived ⟨309485009821345068741558276,137438953472⟩ [.unit 203 21 false,.unit 83 18 true,.unit 81 1 true,.unit 209 36 true,.unit 30 20 false,.unit 55 69 false,.unit 210 35 false,.unit 90 3 true,.unit 211 53 true,.unit 15 5 false,.unit 101 4 true,.unit 107 8 true,.conflict 201]⟩,
⟨213,.derived ⟨309485009821346305702625280,117093624671371264⟩ [.unit 66 87 false,.unit 70 120 false,.unit 53 39 false,.conflict 156]⟩,
⟨214,.derived ⟨309485009825849905331568648,81064827652407296⟩ [.unit 96 4 true,.unit 213 55 false,.unit 99 7 true,.unit 133 71 true,.conflict 21]⟩,
⟨215,.derived ⟨309485009821345068741558276,9007199254740992⟩ [.unit 83 18 true,.unit 212 37 false,.unit 195 36 true,.unit 193 35 true,.unit 29 19 false,.unit 50 52 false,.unit 30 20 false,.unit 92 5 true,.unit 203 21 false,.unit 81 1 true,.unit 15 3 false,.unit 96 4 true,.unit 19 69 false,.unit 140 72 true,.unit 201 8 false,.unit 207 40 false,.unit 100 56 true,.unit 214 23 true,.unit 204 22 false,.unit 205 6 false,.unit 98 54 true,.unit 65 86 false,.unit 69 104 false,.unit 52 38 false,.conflict 147]⟩,
⟨216,.derived ⟨20282719088661491769290874945540,0⟩ [.unit 83 18 true,.unit 212 37 false,.unit 195 36 true,.unit 193 35 true,.unit 29 19 false,.unit 203 21 false,.unit 215 53 false,.unit 137 56 true,.unit 50 52 false,.unit 30 20 false,.unit 92 5 true,.unit 188 69 true,.unit 19 4 false,.unit 96 3 true,.unit 18 8 false,.unit 54 40 false,.unit 142 6 true,.unit 155 86 true,.conflict 23]⟩,
⟨217,.derived ⟨4503599633137664,20282409608374108964410934427648⟩ [.unit 75 70 false,.unit 69 54 false,.conflict 132]⟩,
⟨218,.derived ⟨309485009821345068745752580,0⟩ [.unit 212 37 false,.unit 92 5 true,.unit 195 36 true,.unit 193 35 true,.unit 50 52 false,.unit 215 53 false,.unit 188 69 true,.unit 19 4 false,.unit 83 18 true,.unit 30 20 false,.unit 29 19 false,.unit 203 21 false,.unit 137 56 true,.unit 96 3 true,.unit 18 8 false,.unit 104 72 true,.unit 217 104 false,.unit 216 38 true,.unit 52 54 false,.unit 56 70 false,.conflict 132]⟩,
⟨219,.derived ⟨309485009821346305702625280,7673845534731892948992⟩ [.unit 72 87 false,.unit 57 39 false,.unit 76 120 false,.conflict 156]⟩,
⟨220,.derived ⟨309485009821345068741558276,0⟩ [.unit 203 21 false,.unit 83 18 true,.unit 81 1 true,.unit 212 37 false,.unit 92 5 true,.unit 195 36 true,.unit 193 35 true,.unit 30 20 false,.unit 50 52 false,.unit 29 19 false,.unit 215 53 false,.unit 188 69 true,.unit 137 56 true,.unit 19 4 false,.unit 54 40 false,.unit 96 3 true,.unit 18 8 false,.unit 104 72 true,.unit 218 22 true,.unit 204 23 false,.unit 219 71 false,.unit 103 7 true,.unit 133 55 true,.conflict 17]⟩,
⟨221,.derived ⟨4,20971520⟩ [.unit 81 1 true,.unit 7 8 false,.unit 83 18 true,.unit 34 40 false,.unit 198 104 true,.conflict 48]⟩,
⟨222,.derived ⟨1180596124317044441104,0⟩ [.unit 132 54 true,.unit 96 3 true,.unit 102 6 true,.conflict 16]⟩,
⟨223,.derived ⟨1180596124454482870276,18014398509482000⟩ [.unit 203 21 false,.unit 92 5 true,.unit 19 69 false,.unit 188 53 true,.unit 138 86 true,.conflict 65]⟩,
⟨224,.derived ⟨4503599637331968,152⟩ [.unit 21 71 false,.unit 17 55 false,.conflict 133]⟩
]
def entries14 : List (Entry 9) := [
⟨225,.derived ⟨1180596124317052305412,34359738368⟩ [.unit 83 18 true,.unit 29 19 false,.unit 203 21 false,.unit 132 54 true,.unit 52 38 false,.unit 222 4 true,.unit 223 37 true,.unit 51 53 false,.unit 131 69 true,.unit 19 5 false,.unit 97 3 true,.unit 16 6 false,.unit 105 86 true,.unit 224 7 false,.unit 106 87 true,.unit 77 103 false,.unit 60 39 false,.conflict 111]⟩,
⟨226,.derived ⟨1180591620992297599172,22518032496590848⟩ [.unit 50 36 false,.unit 91 4 true,.unit 14 3 false,.unit 83 18 true,.unit 29 19 false,.unit 99 55 true,.unit 63 71 false,.unit 53 39 false,.unit 68 103 false,.conflict 145]⟩,
⟨227,.derived ⟨13631492,4503633987108864⟩ [.unit 83 18 true,.unit 29 19 false,.unit 203 21 false,.unit 81 1 true,.unit 50 36 false,.unit 195 37 true,.unit 91 4 true,.unit 51 53 false,.unit 14 3 false,.unit 97 5 true,.unit 205 6 false,.unit 98 54 true,.unit 62 70 false,.unit 52 38 false,.unit 226 7 true,.unit 24 87 false,.conflict 202]⟩,
⟨228,.derived ⟨11534336,176⟩ [.unit 19 69 false,.unit 24 87 false,.unit 21 71 false,.conflict 139]⟩,
⟨229,.derived ⟨13631492,34359738416⟩ [.unit 227 52 false,.unit 225 70 true,.unit 20 6 false,.unit 83 18 true,.unit 29 19 false,.unit 203 21 false,.unit 19 69 false,.unit 131 53 true,.unit 51 37 false,.unit 15 3 false,.unit 195 36 true,.unit 98 54 true,.unit 56 38 false,.unit 65 86 false,.unit 228 7 false,.unit 99 55 true,.unit 66 87 false,.unit 53 39 false,.unit 68 103 false,.conflict 146]⟩,
⟨230,.derived ⟨13631492,34359738384⟩ [.unit 227 52 false,.unit 225 70 true,.unit 83 18 true,.unit 29 19 false,.unit 203 21 false,.unit 20 6 false,.unit 229 5 false,.unit 92 37 true,.unit 105 86 true,.unit 51 53 false,.unit 71 69 false,.conflict 131]⟩,
⟨231,.derived ⟨137448390868,1770887431076116955136⟩ [.unit 71 86 false,.unit 91 36 true,.unit 56 38 false,.unit 103 71 true,.unit 72 87 false,.unit 57 39 false,.unit 74 103 false,.conflict 146]⟩,
⟨232,.derived ⟨13631492,34359738368⟩ [.unit 83 18 true,.unit 29 19 false,.unit 203 21 false,.unit 227 52 false,.unit 225 70 true,.unit 230 4 false,.unit 91 36 true,.unit 96 3 true,.unit 210 37 false,.unit 92 5 true,.unit 15 53 false,.unit 188 69 true,.unit 71 86 false,.unit 135 54 true,.unit 16 6 false,.unit 231 7 true,.unit 24 87 false,.unit 17 55 false,.conflict 136]⟩,
⟨233,.derived ⟨4,1048576⟩ [.unit 83 18 true,.unit 81 1 true,.unit 30 36 false,.conflict 169]⟩,
⟨234,.derived ⟨11010048,168⟩ [.unit 15 53 false,.unit 24 87 false,.unit 17 55 false,.conflict 136]⟩,
⟨235,.derived ⟨34363932804,3541774862152233910304⟩ [.unit 206 36 true,.unit 57 39 false,.unit 193 37 true,.unit 55 69 false,.unit 90 3 true,.unit 15 53 false,.unit 183 52 true,.unit 81 1 true,.unit 2 19 false,.unit 203 21 false,.unit 62 54 false,.unit 56 38 false,.unit 135 86 true,.unit 23 6 false,.unit 74 103 false,.conflict 111]⟩,
⟨236,.derived ⟨12582932,0⟩ [.unit 233 20 false,.unit 232 35 false,.unit 206 36 true,.unit 193 37 true,.unit 55 69 false,.unit 81 1 true,.unit 90 3 true,.unit 2 19 false,.unit 203 21 false,.unit 101 5 true,.unit 234 7 false,.unit 103 71 true,.unit 235 70 false,.unit 138 86 true,.unit 102 6 true,.conflict 23]⟩,
⟨237,.derived ⟨1180591620717423886340,0⟩ [.unit 233 20 false,.unit 232 35 false,.unit 206 36 true,.unit 193 37 true,.unit 55 69 false,.unit 81 1 true,.unit 90 3 true,.unit 2 19 false,.unit 203 21 false,.unit 236 4 true,.unit 14 52 false,.unit 131 53 true,.unit 138 86 true,.unit 132 54 true,.conflict 65]⟩,
⟨238,.derived ⟨12582916,0⟩ [.unit 233 20 false,.unit 203 21 false,.unit 81 1 true,.unit 232 35 false,.unit 90 3 true,.unit 206 36 true,.unit 2 19 false,.unit 193 37 true,.unit 55 69 false,.unit 236 4 true,.unit 14 52 false,.unit 224 7 false,.unit 131 53 true,.unit 15 5 false,.unit 106 87 true,.unit 60 39 false,.unit 66 55 false,.unit 133 71 true,.unit 237 70 true,.unit 56 38 false,.unit 20 6 false,.unit 111 103 true,.conflict 74]⟩,
⟨239,.derived ⟨4,16777216⟩ [.unit 83 18 true,.unit 81 1 true,.unit 34 40 false,.unit 7 8 false,.unit 221 22 false,.unit 238 23 true,.unit 33 39 false,.unit 6 7 false,.unit 49 120 false,.conflict 113]⟩,
⟨240,.derived ⟨590295810358710370564,1180600627916666044416⟩ [.unit 239 24 false,.unit 220 88 true,.unit 199 40 false,.unit 233 20 false,.unit 203 21 false,.unit 67 56 false,.unit 100 3 true,.unit 15 5 false,.unit 92 37 true,.unit 101 4 true,.unit 51 35 false,.unit 14 52 false,.unit 20 6 false,.unit 206 36 true,.unit 134 72 true,.unit 105 86 true,.unit 56 38 false,.unit 75 104 false,.unit 65 54 false,.conflict 144]⟩
]
def entries15 : List (Entry 9) := [
⟨241,.derived ⟨20282409603651670423981615743236,1180596124317038673920⟩ [.unit 62 54 false,.unit 239 24 false,.unit 220 88 true,.unit 199 40 false,.unit 233 20 false,.unit 90 3 true,.unit 206 36 true,.unit 14 4 false,.unit 56 38 false,.unit 104 72 true,.unit 150 56 true,.conflict 64]⟩,
⟨242,.derived ⟨590295810358710370564,1180591620717411303424⟩ [.unit 239 24 false,.unit 220 88 true,.unit 199 40 false,.unit 233 20 false,.unit 203 21 false,.unit 240 53 false,.unit 131 52 true,.unit 62 54 false,.unit 135 86 true,.unit 78 104 false,.unit 241 35 true,.unit 50 36 false,.unit 195 37 true,.unit 91 4 true,.unit 59 38 false,.unit 20 6 false,.conflict 142]⟩,
⟨243,.derived ⟨1180591620786135499012,77371252459839866808565760⟩ [.unit 239 24 false,.unit 220 88 true,.unit 78 104 false,.unit 199 40 false,.unit 233 20 false,.unit 195 37 true,.unit 91 4 true,.unit 59 38 false,.unit 14 3 false,.unit 152 72 true,.unit 100 56 true,.conflict 64]⟩,
⟨244,.derived ⟨590295810358710370564,4503599627370496⟩ [.unit 239 24 false,.unit 220 88 true,.unit 233 20 false,.unit 203 21 false,.unit 242 70 false,.unit 138 86 true,.unit 78 104 false,.unit 199 40 false,.unit 243 36 true,.unit 50 35 false,.unit 193 37 true,.unit 90 3 true,.unit 59 38 false,.unit 14 4 false,.unit 142 6 true,.unit 101 5 true,.conflict 23]⟩,
⟨245,.derived ⟨590295810358710370564,0⟩ [.unit 233 20 false,.unit 203 21 false,.unit 242 70 false,.unit 138 86 true,.unit 244 52 false,.unit 131 53 true,.unit 132 54 true,.conflict 65]⟩,
⟨246,.derived ⟨4,524288⟩ [.unit 83 18 true,.unit 81 1 true,.unit 29 35 false,.unit 2 3 false,.conflict 90]⟩,
⟨247,.derived ⟨1180591620717415497988,0⟩ [.unit 239 24 false,.unit 220 88 true,.unit 246 19 false,.unit 245 69 true,.unit 73 72 false,.unit 233 20 false,.unit 104 4 true,.unit 203 21 false,.unit 19 5 false,.unit 92 37 true,.unit 55 36 false,.unit 206 35 true,.unit 51 53 false,.unit 97 3 true,.unit 14 52 false,.unit 134 56 true,.unit 199 40 false,.unit 132 54 true,.unit 69 104 false,.unit 52 38 false,.conflict 152]⟩,
⟨248,.derived ⟨4194564,0⟩ [.unit 246 19 false,.unit 239 24 false,.unit 220 88 true,.unit 233 20 false,.unit 203 21 false,.unit 245 69 true,.unit 73 72 false,.unit 104 4 true,.unit 19 5 false,.unit 247 70 true,.unit 71 86 false,.unit 20 6 false,.conflict 105]⟩,
⟨249,.derived ⟨4194308,1770887431076116955136⟩ [.unit 239 24 false,.unit 220 88 true,.unit 248 8 true,.unit 25 5 false,.unit 92 37 true,.unit 203 21 false,.unit 55 36 false,.unit 71 86 false,.unit 91 4 true,.unit 105 6 true,.conflict 20]⟩,
⟨250,.derived ⟨590304817557960392740,0⟩ [.unit 233 20 false,.unit 203 21 false,.unit 101 4 true,.unit 246 19 false,.unit 131 52 true,.unit 97 3 true,.conflict 14]⟩,
⟨251,.derived ⟨4194308,1180591620717411303424⟩ [.unit 239 24 false,.unit 220 88 true,.unit 248 8 true,.unit 25 5 false,.unit 92 37 true,.unit 246 19 false,.unit 199 40 false,.unit 233 20 false,.unit 203 21 false,.unit 249 69 false,.unit 101 4 true,.unit 20 6 false,.unit 105 86 true,.unit 78 104 false,.unit 59 38 false,.unit 250 53 true,.unit 67 56 false,.unit 65 54 false,.unit 51 35 false,.conflict 150]⟩,
⟨252,.derived ⟨590295810358709846020,0⟩ [.unit 251 70 false,.unit 239 24 false,.unit 220 88 true,.unit 248 8 true,.unit 25 5 false,.unit 92 37 true,.unit 246 19 false,.unit 199 40 false,.unit 233 20 false,.unit 203 21 false,.unit 250 53 true,.unit 138 86 true,.unit 67 56 false,.unit 65 54 false,.unit 51 35 false,.unit 78 104 false,.unit 59 38 false,.conflict 150]⟩,
⟨253,.derived ⟨4194308,0⟩ [.unit 246 19 false,.unit 239 24 false,.unit 220 88 true,.unit 233 20 false,.unit 203 21 false,.unit 248 8 true,.unit 25 5 false,.unit 92 37 true,.unit 252 69 true,.unit 73 72 false,.unit 55 36 false,.unit 91 4 true,.unit 206 35 true,.unit 51 53 false,.unit 97 3 true,.unit 18 56 false,.unit 14 52 false,.conflict 134]⟩,
⟨254,.derived ⟨36,590295810358705651712⟩ [.unit 239 24 false,.unit 220 88 true,.unit 73 72 false,.unit 81 1 true,.unit 253 22 true,.unit 204 23 false,.unit 246 19 false,.unit 199 40 false,.unit 233 20 false,.unit 203 21 false,.unit 92 37 true,.unit 55 36 false,.unit 91 4 true,.unit 206 35 true,.unit 51 53 false,.unit 97 3 true,.unit 14 52 false,.unit 224 7 false,.unit 134 56 true,.unit 106 87 true,.unit 18 8 false,.unit 79 120 false,.unit 60 39 false,.conflict 113]⟩,
⟨255,.derived ⟨4,590295810358705651712⟩ [.unit 239 24 false,.unit 220 88 true,.unit 233 20 false,.unit 73 72 false,.unit 254 5 true,.unit 19 4 false,.unit 25 8 false,.conflict 104]⟩,
⟨256,.derived ⟨404,0⟩ [.unit 239 24 false,.unit 233 20 false,.unit 104 72 true,.unit 91 36 true,.unit 81 1 true,.unit 253 22 true,.unit 204 23 false,.unit 220 88 true,.unit 199 40 false,.unit 103 71 true,.unit 57 39 false,.unit 76 120 false,.conflict 143]⟩
]
def entries16 : List (Entry 9) := [
⟨257,.derived ⟨20,32⟩ [.unit 239 24 false,.unit 220 88 true,.unit 25 8 false,.unit 81 1 true,.unit 253 22 true,.unit 204 23 false,.unit 246 19 false,.unit 233 20 false,.unit 203 21 false,.unit 91 36 true,.unit 256 7 true,.unit 234 3 false,.unit 90 35 true,.unit 96 52 true,.conflict 50]⟩,
⟨258,.derived ⟨12,32⟩ [.unit 203 21 false,.unit 81 1 true,.unit 253 22 true,.unit 204 23 false,.unit 233 20 false,.unit 257 4 true,.unit 228 7 false,.unit 239 24 false,.unit 220 88 true,.unit 25 8 false,.unit 246 19 false,.unit 199 40 false,.unit 90 35 true,.unit 100 56 true,.unit 99 55 true,.unit 70 120 false,.unit 53 39 false,.conflict 113]⟩,
⟨259,.derived ⟨4,32⟩ [.unit 255 69 false,.unit 246 19 false,.unit 233 20 false,.unit 203 21 false,.unit 257 4 true,.unit 258 3 true,.unit 15 53 false,.unit 14 52 false,.conflict 131]⟩,
⟨260,.derived ⟨4,0⟩ [.unit 81 1 true,.unit 203 21 false,.unit 233 20 false,.unit 239 24 false,.unit 220 88 true,.unit 199 40 false,.unit 246 19 false,.unit 253 22 true,.unit 204 23 false,.unit 255 69 false,.unit 259 5 false,.unit 92 37 true,.unit 101 4 true,.unit 250 53 true,.unit 67 56 false,.unit 51 35 false,.unit 90 3 true,.unit 14 52 false,.unit 224 7 false,.unit 134 72 true,.unit 106 87 true,.unit 22 8 false,.unit 79 120 false,.unit 60 39 false,.conflict 113]⟩,
⟨261,.derived ⟨68721049600,8⟩ [.unit 260 2 true,.unit 8 35 false,.unit 93 18 true,.unit 1 1 false,.unit 85 4 true,.unit 125 52 true,.conflict 14]⟩,
⟨262,.derived ⟨68719476736,24379392⟩ [.unit 43 72 false,.unit 46 88 false,.unit 34 40 false,.unit 40 69 false,.unit 31 37 false,.unit 32 38 false,.unit 48 104 false,.unit 44 86 false,.unit 41 70 false,.conflict 164]⟩,
⟨263,.derived ⟨68719476736,216⟩ [.unit 260 2 true,.unit 16 54 false,.unit 20 70 false,.unit 11 38 false,.unit 14 52 false,.unit 8 35 false,.unit 12 39 false,.unit 21 71 false,.unit 17 55 false,.unit 26 103 false,.conflict 157]⟩,
⟨264,.derived ⟨288,1310728⟩ [.unit 260 2 true,.unit 8 35 false,.unit 1 1 false,.unit 86 21 true,.unit 31 37 false,.unit 193 36 false,.unit 40 69 false,.unit 110 4 true,.unit 89 24 true,.unit 34 40 false,.unit 46 88 false,.unit 262 22 false,.unit 87 6 true,.unit 263 7 false,.unit 88 23 true,.unit 33 39 false,.unit 45 87 false,.unit 49 120 false,.conflict 148]⟩,
⟨265,.derived ⟨68719476736,344⟩ [.unit 260 2 true,.unit 22 72 false,.unit 18 56 false,.unit 13 40 false,.unit 14 52 false,.unit 8 35 false,.unit 11 38 false,.unit 20 70 false,.unit 27 104 false,.unit 16 54 false,.conflict 158]⟩,
⟨266,.derived ⟨68719476736,15990784⟩ [.unit 41 70 false,.unit 44 86 false,.unit 32 38 false,.unit 40 69 false,.unit 31 37 false,.unit 33 39 false,.unit 45 87 false,.unit 42 71 false,.unit 47 103 false,.conflict 163]⟩,
⟨267,.derived ⟨524320,8⟩ [.unit 260 2 true,.unit 8 35 false,.unit 93 18 true,.unit 1 1 false,.unit 86 21 true,.unit 31 37 false,.unit 193 36 false,.unit 261 20 true,.unit 40 69 false,.unit 110 4 true,.unit 264 8 true,.unit 13 40 false,.unit 18 56 false,.unit 265 6 false,.unit 87 22 true,.unit 262 24 false,.unit 266 23 false,.unit 88 7 true,.unit 12 39 false,.unit 28 120 false,.unit 17 55 false,.conflict 151]⟩,
⟨268,.derived ⟨32,7340034⟩ [.unit 40 69 false,.unit 3 4 false,.unit 5 6 false,.unit 44 86 false,.unit 41 70 false,.conflict 121]⟩,
⟨269,.derived ⟨304,19922944⟩ [.unit 40 69 false,.unit 46 88 false,.unit 43 72 false,.conflict 123]⟩,
⟨270,.derived ⟨1924174970880,0⟩ [.unit 129 104 true,.unit 128 103 true,.unit 130 120 true,.conflict 80]⟩,
⟨271,.derived ⟨1374419419144,0⟩ [.unit 260 2 true,.unit 84 1 true,.unit 1 18 false,.unit 93 35 true,.unit 270 39 true,.unit 12 7 false,.unit 53 55 false,.conflict 99]⟩,
⟨272,.derived ⟨32,11534338⟩ [.unit 40 69 false,.unit 3 4 false,.unit 45 87 false,.unit 6 7 false,.unit 42 71 false,.conflict 122]⟩
]
def entries17 : List (Entry 9) := [
⟨273,.derived ⟨4718600,274877906944⟩ [.unit 260 2 true,.unit 84 1 true,.unit 1 18 false,.unit 93 35 true,.unit 11 6 false,.unit 52 54 false,.conflict 98]⟩,
⟨274,.derived ⟨32,19922946⟩ [.unit 3 4 false,.unit 7 8 false,.conflict 269]⟩,
⟨275,.derived ⟨68720001056,0⟩ [.unit 260 2 true,.unit 267 3 false,.unit 84 1 true,.unit 1 18 false,.unit 93 35 true,.unit 194 37 true,.unit 94 20 true,.unit 51 53 false,.unit 97 21 true,.unit 268 22 false,.unit 272 23 false,.unit 273 38 false,.unit 274 24 false,.unit 271 40 true,.unit 13 8 false,.unit 54 56 false,.conflict 100]⟩,
⟨276,.derived ⟨8,1202590842880⟩ [.unit 260 2 true,.unit 50 52 false,.unit 9 4 false,.unit 13 8 false,.unit 58 72 false,.unit 54 56 false,.conflict 117]⟩,
⟨277,.derived ⟨1099541512200,0⟩ [.unit 273 38 false,.conflict 271]⟩,
⟨278,.derived ⟨2621472,0⟩ [.unit 260 2 true,.unit 267 3 false,.unit 84 1 true,.unit 1 18 false,.unit 93 35 true,.unit 95 37 true,.unit 97 53 true,.conflict 51]⟩,
⟨279,.derived ⟨524320,0⟩ [.unit 260 2 true,.unit 267 3 false,.unit 84 1 true,.unit 1 18 false,.unit 93 35 true,.unit 275 36 true,.unit 9 4 false,.unit 50 52 false,.unit 96 20 true,.unit 276 40 false,.unit 278 21 true,.unit 268 22 false,.unit 274 24 false,.unit 277 23 true,.conflict 272]⟩,
⟨280,.derived ⟨56,3145728⟩ [.unit 279 19 true,.unit 35 52 false,.unit 40 69 false,.unit 36 53 false,.conflict 114]⟩,
⟨281,.derived ⟨10485792,687194767360⟩ [.unit 260 2 true,.unit 12 7 false,.unit 60 87 false,.conflict 106]⟩,
⟨282,.derived ⟨6291488,412316860416⟩ [.unit 260 2 true,.unit 11 6 false,.unit 59 86 false,.conflict 105]⟩,
⟨283,.derived ⟨1099543347232,0⟩ [.unit 95 37 true,.unit 282 38 false,.unit 281 39 false,.conflict 270]⟩,
⟨284,.derived ⟨8,9961474⟩ [.unit 35 52 false,.unit 3 4 false,.unit 6 7 false,.unit 42 71 false,.unit 38 55 false,.conflict 116]⟩,
⟨285,.derived ⟨31719456,0⟩ [.unit 260 2 true,.unit 95 37 true,.unit 283 40 true,.unit 13 8 false,.unit 61 88 false,.conflict 107]⟩,
⟨286,.derived ⟨8,18350082⟩ [.unit 35 52 false,.unit 3 4 false,.unit 7 8 false,.unit 43 72 false,.unit 39 56 false,.conflict 117]⟩,
⟨287,.derived ⟨262184,1048576⟩ [.unit 82 1 true,.unit 279 19 true,.unit 3 4 false,.unit 35 52 false,.unit 280 21 false,.unit 284 23 false,.unit 286 24 false,.unit 285 22 true,.unit 5 6 false,.unit 41 70 false,.unit 37 54 false,.conflict 115]⟩,
⟨288,.derived ⟨3407904,0⟩ [.unit 260 2 true,.unit 94 36 true,.unit 9 4 false,.unit 95 37 true,.unit 101 69 true,.conflict 55]⟩
]
def entries18 : List (Entry 9) := [
⟨289,.derived ⟨262184,4194304⟩ [.unit 279 19 true,.unit 287 20 false,.unit 288 21 true,.unit 36 53 false,.unit 82 1 true,.unit 5 6 false,.unit 37 54 false,.unit 44 86 false,.conflict 118]⟩,
⟨290,.derived ⟨1374420205568,0⟩ [.unit 260 2 true,.unit 94 36 true,.unit 9 4 false,.unit 270 39 true,.unit 12 7 false,.unit 57 71 false,.conflict 103]⟩,
⟨291,.derived ⟨262184,8388608⟩ [.unit 279 19 true,.unit 287 20 false,.unit 288 21 true,.unit 36 53 false,.unit 82 1 true,.unit 45 87 false,.unit 6 7 false,.unit 38 55 false,.conflict 119]⟩,
⟨292,.derived ⟨262184,16777216⟩ [.unit 279 19 true,.unit 287 20 false,.unit 288 21 true,.unit 36 53 false,.unit 82 1 true,.unit 46 88 false,.unit 7 8 false,.unit 39 56 false,.conflict 120]⟩,
⟨293,.derived ⟨40,34359738368⟩ [.unit 260 2 true,.unit 279 19 true,.unit 29 18 false,.unit 287 20 false,.unit 94 36 true,.unit 9 4 false,.unit 276 40 false,.unit 289 22 false,.unit 291 23 false,.unit 292 24 false,.unit 290 38 true,.unit 11 6 false,.unit 56 70 false,.conflict 102]⟩,
⟨294,.derived ⟨5242880,343597383680⟩ [.unit 260 2 true,.unit 9 4 false,.unit 11 6 false,.unit 56 70 false,.conflict 102]⟩,
⟨295,.derived ⟨262184,0⟩ [.unit 260 2 true,.unit 287 20 false,.unit 289 22 false,.unit 291 23 false,.unit 292 24 false,.unit 94 36 true,.unit 9 4 false,.unit 294 38 false,.unit 290 40 true,.unit 13 8 false,.unit 58 72 false,.conflict 104]⟩,
⟨296,.derived ⟨40,0⟩ [.unit 260 2 true,.unit 279 19 true,.unit 293 35 false,.unit 295 18 true,.unit 1 1 false,.unit 86 21 true,.unit 31 37 false,.unit 36 53 false,.conflict 109]⟩,
⟨297,.derived ⟨32,80⟩ [.unit 260 2 true,.unit 296 3 true,.unit 8 35 false,.unit 279 19 true,.unit 2 1 false,.unit 82 18 true,.unit 86 21 true,.unit 31 37 false,.unit 193 36 false,.unit 263 7 false,.unit 265 8 false,.unit 88 23 true,.unit 89 24 true,.unit 33 39 false,.unit 45 87 false,.unit 49 120 false,.unit 34 40 false,.unit 46 88 false,.conflict 148]⟩,
⟨298,.derived ⟨48,0⟩ [.unit 260 2 true,.unit 296 3 true,.unit 8 35 false,.unit 279 19 true,.unit 2 1 false,.unit 82 18 true,.unit 86 21 true,.unit 31 37 false,.unit 193 36 false,.unit 85 20 true,.unit 110 69 true,.conflict 40]⟩,
⟨299,.derived ⟨32,16777216⟩ [.unit 260 2 true,.unit 279 19 true,.unit 296 3 true,.unit 2 1 false,.unit 86 21 true,.unit 298 4 true,.unit 297 6 false,.unit 87 22 true,.unit 44 86 false,.unit 37 54 false,.unit 82 18 true,.unit 32 38 false,.unit 36 53 false,.unit 31 37 false,.unit 8 35 false,.unit 34 40 false,.unit 46 88 false,.unit 48 104 false,.unit 39 56 false,.conflict 161]⟩,
⟨300,.derived ⟨32,8388608⟩ [.unit 260 2 true,.unit 279 19 true,.unit 296 3 true,.unit 2 1 false,.unit 86 21 true,.unit 298 4 true,.unit 297 6 false,.unit 87 22 true,.unit 44 86 false,.unit 37 54 false,.unit 82 18 true,.unit 32 38 false,.unit 36 53 false,.unit 31 37 false,.unit 8 35 false,.unit 33 39 false,.unit 45 87 false,.unit 47 103 false,.unit 38 55 false,.conflict 160]⟩,
⟨301,.derived ⟨32,0⟩ [.unit 260 2 true,.unit 279 19 true,.unit 296 3 true,.unit 8 35 false,.unit 2 1 false,.unit 82 18 true,.unit 86 21 true,.unit 31 37 false,.unit 36 53 false,.unit 193 36 false,.unit 298 4 true,.unit 14 52 false,.unit 141 69 true,.unit 40 20 false,.unit 299 24 false,.unit 89 8 true,.unit 13 40 false,.unit 22 72 false,.unit 300 23 false,.unit 88 7 true,.unit 12 39 false,.unit 21 71 false,.unit 28 120 false,.conflict 153]⟩,
⟨302,.derived ⟨0,2⟩ [.unit 301 5 true,.unit 260 2 true,.conflict 197]⟩,
⟨303,.derived ⟨0,137438953472⟩ [.unit 301 5 true,.unit 260 2 true,.conflict 10]⟩,
⟨304,.derived ⟨262144,0⟩ [.unit 302 1 false,.conflict 82]⟩
]
def entries19 : List (Entry 9) := [
⟨305,.derived ⟨68719476736,400⟩ [.unit 260 2 true,.unit 301 5 true,.unit 303 37 false,.unit 28 120 false,.unit 13 40 false,.unit 25 88 false,.unit 12 39 false,.unit 24 87 false,.unit 19 69 false,.unit 21 71 false,.unit 22 72 false,.conflict 165]⟩,
⟨306,.derived ⟨45035996273704960,524672⟩ [.unit 304 18 true,.unit 301 5 true,.unit 260 2 true,.unit 303 37 false,.unit 302 1 false,.unit 12 39 false,.unit 24 87 false,.unit 29 35 false,.unit 193 36 false,.unit 25 88 false,.unit 13 40 false,.unit 28 120 false,.unit 162 56 true,.unit 18 3 false,.unit 305 4 false,.unit 85 20 true,.unit 108 52 true,.conflict 35]⟩,
⟨307,.derived ⟨0,23592960⟩ [.unit 304 18 true,.unit 303 37 false,.unit 37 54 false,.unit 36 53 false,.unit 29 35 false,.unit 44 86 false,.unit 32 38 false,.unit 34 40 false,.unit 46 88 false,.unit 48 104 false,.unit 39 56 false,.conflict 161]⟩,
⟨308,.derived ⟨9007199254740992,524672⟩ [.unit 304 18 true,.unit 303 37 false,.unit 302 1 false,.unit 29 35 false,.unit 193 36 false,.unit 305 4 false,.unit 306 55 true,.unit 85 20 true,.unit 17 3 false,.unit 35 52 false,.conflict 108]⟩,
⟨309,.derived ⟨0,6815744⟩ [.unit 302 1 false,.unit 304 18 true,.unit 303 37 false,.unit 44 86 false,.unit 32 38 false,.unit 29 35 false,.unit 36 53 false,.unit 37 54 false,.unit 307 24 false,.unit 89 8 true,.unit 308 7 false,.unit 88 23 true,.unit 33 39 false,.unit 45 87 false,.unit 47 103 false,.unit 38 55 false,.conflict 160]⟩,
⟨310,.derived ⟨0,6291456⟩ [.unit 260 2 true,.unit 302 1 false,.unit 304 18 true,.unit 303 37 false,.unit 309 19 false,.unit 84 3 true,.unit 8 35 false,.unit 193 36 false,.unit 261 20 true,.unit 262 24 false,.unit 266 23 false,.unit 89 8 true,.unit 88 7 true,.unit 13 40 false,.unit 28 120 false,.unit 18 56 false,.unit 12 39 false,.unit 17 55 false,.conflict 151]⟩,
⟨311,.derived ⟨34359738368,328⟩ [.unit 260 2 true,.unit 301 5 true,.unit 303 37 false,.unit 27 104 false,.unit 13 40 false,.unit 25 88 false,.unit 11 38 false,.unit 23 86 false,.unit 15 53 false,.unit 16 54 false,.unit 18 56 false,.conflict 161]⟩,
⟨312,.derived ⟨34359738368,3670016⟩ [.unit 303 37 false,.unit 36 53 false,.unit 193 36 false,.unit 35 52 false,.unit 40 69 false,.conflict 141]⟩,
⟨313,.derived ⟨34359738368,2097408⟩ [.unit 260 2 true,.unit 302 1 false,.unit 301 5 true,.unit 303 37 false,.unit 193 36 false,.unit 310 22 false,.unit 87 6 true,.unit 11 38 false,.unit 23 86 false,.unit 25 88 false,.unit 13 40 false,.unit 27 104 false,.unit 311 3 false,.unit 84 19 true,.unit 312 20 false,.unit 85 4 true,.unit 19 69 false,.unit 22 72 false,.unit 20 70 false,.conflict 164]⟩,
⟨314,.derived ⟨34359738368,11010048⟩ [.unit 302 1 false,.unit 304 18 true,.unit 303 37 false,.unit 313 8 false,.unit 89 24 true,.unit 39 56 false,.unit 36 53 false,.unit 46 88 false,.unit 34 40 false,.unit 33 39 false,.unit 45 87 false,.unit 49 120 false,.unit 38 55 false,.conflict 162]⟩,
⟨315,.derived ⟨34359738368,2621440⟩ [.unit 302 1 false,.unit 301 5 true,.unit 260 2 true,.unit 303 37 false,.unit 193 36 false,.unit 310 22 false,.unit 87 6 true,.unit 11 38 false,.unit 23 86 false,.unit 312 20 false,.unit 85 4 true,.unit 19 69 false,.unit 20 70 false,.unit 314 23 false,.unit 88 7 true,.unit 24 87 false,.unit 12 39 false,.unit 26 103 false,.unit 21 71 false,.conflict 163]⟩,
⟨316,.derived ⟨34372845568,0⟩ [.unit 302 1 false,.unit 260 2 true,.unit 87 6 true,.unit 84 3 true,.unit 16 54 false,.unit 11 38 false,.unit 88 7 true,.unit 12 39 false,.unit 17 55 false,.unit 26 103 false,.conflict 149]⟩,
⟨317,.derived ⟨34359738368,2097152⟩ [.unit 302 1 false,.unit 304 18 true,.unit 303 37 false,.unit 310 22 false,.unit 193 36 false,.unit 313 8 false,.unit 89 24 true,.unit 34 40 false,.unit 46 88 false,.unit 315 19 false,.unit 84 3 true,.unit 261 20 true,.unit 40 69 false,.unit 43 72 false,.unit 316 23 true,.unit 33 39 false,.unit 45 87 false,.unit 49 120 false,.unit 42 71 false,.conflict 165]⟩,
⟨318,.derived ⟨0,34359738368⟩ [.unit 260 2 true,.unit 304 18 true,.unit 302 1 false,.unit 8 3 false,.unit 29 19 false,.conflict 84]⟩,
⟨319,.derived ⟨0,68719476736⟩ [.unit 318 35 false,.unit 303 37 false,.conflict 193]⟩,
⟨320,.derived ⟨0,2097152⟩ [.unit 318 35 false,.conflict 317]⟩
]
def entries20 : List (Entry 9) := [
⟨321,.derived ⟨524288,0⟩ [.unit 302 1 false,.unit 303 37 false,.unit 320 21 false,.unit 318 35 false,.unit 301 5 true,.unit 84 3 true,.unit 126 53 true,.conflict 15]⟩,
⟨322,.derived ⟨0,26214400⟩ [.unit 304 18 true,.unit 321 19 true,.unit 318 35 false,.unit 319 36 false,.unit 49 120 false,.unit 39 56 false,.unit 34 40 false,.unit 38 55 false,.unit 33 39 false,.unit 35 52 false,.unit 43 72 false,.unit 42 71 false,.conflict 159]⟩,
⟨323,.derived ⟨1048576,0⟩ [.unit 302 1 false,.unit 320 21 false,.unit 319 36 false,.unit 303 37 false,.unit 301 5 true,.unit 85 4 true,.unit 127 69 true,.conflict 19]⟩,
⟨324,.derived ⟨0,4503599627370496⟩ [.unit 323 20 true,.unit 321 19 true,.conflict 35]⟩,
⟨325,.derived ⟨0,12582912⟩ [.unit 304 18 true,.unit 321 19 true,.unit 323 20 true,.unit 324 52 false,.unit 319 36 false,.unit 318 35 false,.unit 42 71 false,.unit 38 55 false,.unit 33 39 false,.unit 32 38 false,.unit 37 54 false,.unit 47 103 false,.unit 41 70 false,.conflict 157]⟩,
⟨326,.derived ⟨0,8388608⟩ [.unit 323 20 true,.unit 302 1 false,.unit 301 5 true,.unit 260 2 true,.unit 303 37 false,.unit 320 21 false,.unit 322 24 false,.unit 89 8 true,.unit 25 88 false,.unit 13 40 false,.unit 325 22 false,.unit 87 6 true,.unit 23 86 false,.unit 11 38 false,.unit 27 104 false,.conflict 155]⟩,
⟨327,.derived ⟨128,0⟩ [.unit 326 23 false,.unit 302 1 false,.conflict 88]⟩,
⟨328,.derived ⟨0,154742504910672534362390528⟩ [.unit 327 7 true,.unit 301 5 true,.conflict 24]⟩,
⟨329,.derived ⟨0,549755813888⟩ [.unit 327 7 true,.unit 260 2 true,.conflict 12]⟩,
⟨330,.derived ⟨4194304,0⟩ [.unit 302 1 false,.unit 301 5 true,.unit 260 2 true,.unit 327 7 true,.unit 328 87 false,.unit 329 39 false,.unit 303 37 false,.unit 320 21 false,.unit 326 23 false,.unit 87 6 true,.unit 23 86 false,.unit 11 38 false,.unit 26 103 false,.conflict 154]⟩,
⟨331,.derived ⟨0,274877906944⟩ [.unit 330 22 true,.unit 304 18 true,.conflict 32]⟩,
⟨332,.derived ⟨0,18014398509481984⟩ [.unit 330 22 true,.unit 321 19 true,.conflict 37]⟩,
⟨333,.derived ⟨0,1180591620717411303424⟩ [.unit 330 22 true,.unit 323 20 true,.conflict 41]⟩,
⟨334,.derived ⟨0,16777216⟩ [.unit 304 18 true,.unit 330 22 true,.unit 321 19 true,.unit 323 20 true,.unit 332 54 false,.unit 333 70 false,.unit 331 38 false,.unit 324 52 false,.unit 318 35 false,.unit 319 36 false,.unit 34 40 false,.unit 48 104 false,.unit 39 56 false,.unit 43 72 false,.conflict 158]⟩,
⟨335,.derived ⟨256,0⟩ [.unit 334 24 false,.unit 302 1 false,.conflict 89]⟩,
⟨336,.derived ⟨0,309485009821345068724781056⟩ [.unit 335 8 true,.unit 301 5 true,.conflict 25]⟩
]
def entries21 : List (Entry 9) := [
⟨337,.derived ⟨0,1099511627776⟩ [.unit 335 8 true,.unit 260 2 true,.conflict 13]⟩,
⟨338,.derived ⟨0,1329227995784915872903807060280344576⟩ [.unit 335 8 true,.unit 327 7 true,.conflict 28]⟩,
⟨339,.derived ⟨0,0⟩ [.unit 338 120 false,.unit 336 88 false,.unit 326 23 false,.unit 320 21 false,.unit 303 37 false,.unit 334 24 false,.unit 337 40 false,.unit 328 87 false,.unit 329 39 false,.conflict 156]⟩
]
def tree : Tree 9 := (.split 177 (.split 81 (.split 33 (.split 17 (.bucket entries0) (.bucket entries1)) (.split 49 (.bucket entries2) (.split 65 (.bucket entries3) (.bucket entries4)))) (.split 129 (.split 97 (.bucket entries5) (.split 113 (.bucket entries6) (.bucket entries7))) (.split 145 (.bucket entries8) (.split 161 (.bucket entries9) (.bucket entries10))))) (.split 257 (.split 209 (.split 193 (.bucket entries11) (.bucket entries12)) (.split 225 (.bucket entries13) (.split 241 (.bucket entries14) (.bucket entries15)))) (.split 305 (.split 273 (.bucket entries16) (.split 289 (.bucket entries17) (.bucket entries18))) (.split 321 (.bucket entries19) (.split 337 (.bucket entries20) (.bucket entries21))))))
theorem checked0 : entries0.all (tree.checkEntry gain 9) = true := by decide +kernel
theorem checked1 : entries1.all (tree.checkEntry gain 9) = true := by decide +kernel
theorem checked2 : entries2.all (tree.checkEntry gain 9) = true := by decide +kernel
theorem checked3 : entries3.all (tree.checkEntry gain 9) = true := by decide +kernel
theorem checked4 : entries4.all (tree.checkEntry gain 9) = true := by decide +kernel
theorem checked5 : entries5.all (tree.checkEntry gain 9) = true := by decide +kernel
theorem checked6 : entries6.all (tree.checkEntry gain 9) = true := by decide +kernel
theorem checked7 : entries7.all (tree.checkEntry gain 9) = true := by decide +kernel
theorem checked8 : entries8.all (tree.checkEntry gain 9) = true := by decide +kernel
theorem checked9 : entries9.all (tree.checkEntry gain 9) = true := by decide +kernel
theorem checked10 : entries10.all (tree.checkEntry gain 9) = true := by decide +kernel
theorem checked11 : entries11.all (tree.checkEntry gain 9) = true := by decide +kernel
theorem checked12 : entries12.all (tree.checkEntry gain 9) = true := by decide +kernel
theorem checked13 : entries13.all (tree.checkEntry gain 9) = true := by decide +kernel
theorem checked14 : entries14.all (tree.checkEntry gain 9) = true := by decide +kernel
theorem checked15 : entries15.all (tree.checkEntry gain 9) = true := by decide +kernel
theorem checked16 : entries16.all (tree.checkEntry gain 9) = true := by decide +kernel
theorem checked17 : entries17.all (tree.checkEntry gain 9) = true := by decide +kernel
theorem checked18 : entries18.all (tree.checkEntry gain 9) = true := by decide +kernel
theorem checked19 : entries19.all (tree.checkEntry gain 9) = true := by decide +kernel
theorem checked20 : entries20.all (tree.checkEntry gain 9) = true := by decide +kernel
theorem checked21 : entries21.all (tree.checkEntry gain 9) = true := by decide +kernel
end UniformD9FiveH57Seed20
end Erdos23SwitchSat
