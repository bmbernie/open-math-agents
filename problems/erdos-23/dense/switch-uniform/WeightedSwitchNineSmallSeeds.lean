import WeightedSwitchGraph
namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0
namespace NineReducedH57Seed03
def weights : List ℕ := [4,4,4,3,1,1,1]
def gain (i : Fin 7) : ℕ := weights.get i
def rows : List (Row 7) := [
.triangle 0 1 2,
.triangle 0 1 3,
.triangle 0 1 4,
.triangle 0 1 5,
.triangle 0 1 6,
.triangle 0 2 3,
.triangle 0 2 4,
.triangle 0 2 5,
.triangle 0 2 6,
.triangle 0 3 4,
.triangle 0 3 5,
.triangle 0 3 6,
.triangle 0 4 5,
.triangle 0 4 6,
.triangle 0 5 6,
.triangle 1 2 3,
.triangle 1 2 4,
.triangle 1 2 5,
.triangle 1 2 6,
.triangle 1 3 4,
.triangle 1 3 5,
.triangle 1 3 6,
.triangle 1 4 6,
.triangle 1 5 6,
.triangle 2 3 4,
.triangle 2 3 5,
.triangle 2 3 6,
.triangle 2 4 5,
.triangle 2 4 6,
.triangle 2 5 6,
.triangle 4 5 6,
.switch [0,1,2] [(0,1),(0,2)],
.switch [0,1,2] [(0,1),(1,2)],
.switch [0,1,2] [(0,2),(1,2)],
.switch [0,1,3] [(0,1),(0,3)],
.switch [0,1,3] [(0,1),(1,3)],
.switch [0,1,3] [(0,3),(1,3)],
.switch [0,1,4] [(0,1),(0,4),(1,4)],
.switch [0,1,5] [(0,1),(0,5),(1,5)],
.switch [0,1,6] [(0,1),(0,6),(1,6)],
.switch [0,2,3] [(0,2),(0,3)],
.switch [0,2,3] [(0,2),(2,3)],
.switch [0,2,3] [(0,3),(2,3)],
.switch [0,2,4] [(0,2),(0,4),(2,4)],
.switch [0,2,5] [(0,2),(0,5),(2,5)],
.switch [0,2,6] [(0,2),(0,6),(2,6)],
.switch [1,2,3] [(1,2),(1,3)],
.switch [1,2,3] [(1,2),(2,3)],
.switch [1,2,3] [(1,3),(2,3)],
.switch [1,2,4] [(1,2),(1,4),(2,4)],
.switch [1,2,5] [(1,2),(1,5),(2,5)],
.switch [1,2,6] [(1,2),(1,6),(2,6)],
.switch [0,3,4,5] [(0,3),(0,4),(0,5),(3,4),(3,5),(4,5)],
.switch [0,3,4,6] [(0,3),(0,4),(0,6),(3,4),(3,6),(4,6)],
.switch [0,3,5,6] [(0,3),(0,5),(0,6),(3,5),(3,6),(5,6)],
.switch [1,3,4,5] [(1,3),(1,4),(1,5),(3,4),(3,5),(4,5)],
.switch [1,3,4,6] [(1,3),(1,4),(1,6),(3,4),(3,6),(4,6)],
.switch [1,3,5,6] [(1,3),(1,5),(1,6),(3,5),(3,6),(5,6)],
.switch [2,3,4,5] [(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)],
.switch [2,3,4,6] [(2,3),(2,4),(2,6),(3,4),(3,6),(4,6)],
.switch [2,3,5,6] [(2,3),(2,5),(2,6),(3,5),(3,6),(5,6)]
]
theorem rowOk : rows.all (Row.check gain 9) = true := by decide +kernel
def db0 : Database (Edge 7) := rowsAt 1 rows
def block0 : List (Step (Edge 7)) := [
⟨62,[((1,3),true),((1,2),false),((2,6),true),((3,6),false)],[36,37,1,12,46]⟩,
⟨63,[((1,2),false),((1,3),false),((1,6),true),((4,6),false),((5,6),false)],[31,16,42,1,40,14,15,38,39,17,20,18,21,59]⟩,
⟨64,[((1,3),false),((1,6),true),((4,6),false),((5,6),false)],[31,63,33,52,2,29,30,50,51,20,3,21,4,53]⟩,
⟨65,[((2,6),false),((1,3),true),((4,6),false),((5,6),false)],[47,36,1,37,31,29,30,44,45,3,10,4,11,56]⟩,
⟨66,[((1,3),true),((4,6),false),((5,6),false)],[31,36,47,49,1,65,46,14,15,44,45,25,17,26,18,56]⟩,
⟨67,[((0,1),false),((2,6),true),((1,5),true),((1,4),true),((1,6),false),((1,3),false),((4,5),true)],[5,2,46,43,1,50,51,25,7,26,8,53]⟩,
⟨68,[((0,1),true),((1,5),true),((1,4),true),((1,3),false),((4,5),true)],[32,33,35,38,39,16,7,10,8,11,59]⟩,
⟨69,[((4,6),false),((5,6),false)],[31,66,64,23,24,68,67,29,19,50]⟩,
⟨70,[((2,6),false),((1,6),false),((5,6),false)],[24,30,19,51]⟩,
⟨71,[((1,4),false),((0,6),true),((0,1),false),((3,6),true),((1,3),false),((4,6),true)],[2,20,3,54]⟩,
⟨72,[((1,2),true),((1,3),false),((2,6),true),((1,5),true),((1,6),false),((4,6),true)],[22,33,51,5,71,67,50,28]⟩,
⟨73,[((1,4),false),((1,2),false),((3,6),true),((1,3),false),((2,6),true),((4,6),true)],[16,17,20,60]⟩,
⟨74,[((1,3),false),((2,6),true),((1,5),true),((1,6),false),((4,6),true)],[22,72,16,42,1,39,73,68,38,13]⟩,
⟨75,[((2,6),true),((1,5),true),((4,6),true),((1,6),false)],[74,36,47,5,1,46]⟩,
⟨76,[((1,6),false),((5,6),false)],[69,24,70,75]⟩,
⟨77,[((3,4),false),((0,2),true),((2,3),false),((0,3),false)],[25,10,44]⟩,
⟨78,[((1,3),true),((2,6),true),((5,6),false)],[76,52,69,36,37,49,62,1,77,57,17,3,44]⟩,
⟨79,[((2,6),true),((5,6),false)],[76,69,52,78,16,42,43,1,40,12,73,38,7,10,60]⟩,
⟨80,[((0,2),false),((1,2),false),((5,6),false)],[79,76,1,9,40]⟩,
⟨81,[((1,2),false),((5,6),false)],[79,76,69,80,32,41,42,77,2,27,57,17,3,44]⟩,
⟨82,[((5,6),false)],[69,79,81,33,34,47,48,9,2,27,71,50,25,7,54]⟩,
⟨83,[((1,5),false),((3,6),true),((0,6),true),((1,3),false),((0,1),false)],[82,2,21,4,55]⟩,
⟨84,[((1,2),true),((1,6),true)],[82,33,34,47,48,52,9,2,27,83,51,26,8,55]⟩,
⟨85,[((3,5),false),((0,2),true)],[42,41,26,11,45]⟩,
⟨86,[((1,5),false),((0,1),false),((1,2),false)],[1,18,4,45]⟩,
⟨87,[((0,1),false),((1,6),true)],[82,84,1,41,42,2,85,86,58,62,27]⟩,
⟨88,[((0,5),false),((1,6),true)],[82,87,35,40,12,32,9,6,8,11,61]⟩,
⟨89,[((1,6),true)],[82,84,87,32,35,36,40,6,9,12,88,39,18,21,61]⟩,
⟨90,[((1,5),false),((0,1),true)],[89,82,36,22,32,35,6,33,19,18,21,61]⟩,
⟨91,[((0,1),true)],[89,82,32,33,35,36,19,6,22,90,39,8,11,61]⟩,
⟨92,[((0,6),false)],[91,89,5]⟩,
⟨93,[((2,3),true)],[91,42,48,1]⟩,
⟨94,[((0,2),false),((3,5),true),((1,5),true),((3,6),true)],[91,93,82,92,1,6,51,55,8]⟩,
⟨95,[((0,2),true)],[92,89,34,46,19]⟩,
⟨96,[((1,2),false)],[95,91,1]⟩,
⟨97,[((1,3),true)],[96,47]⟩,
⟨98,[((1,5),true),((3,6),true)],[93,96,95,94,51,26]⟩,
⟨99,[((3,6),true)],[91,92,97,83,98]⟩,
⟨100,[],[97,99,89,22]⟩
]
theorem check0 : replay db0 block0 = true := by decide +kernel
theorem unsat (A : Edge 7 → Bool) (sat0 : allSat A db0) : False := by
  exact replay_sound check0 A sat0
def certificate : CertifiedSeed 9 :=
  ⟨weights, (by decide +kernel), eliminates_from_unsat gain 9 rows rowOk unsat⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end NineReducedH57Seed03

namespace NineReducedH58Seed12
def weights : List ℕ := [6,4]
def gain (i : Fin 2) : ℕ := weights.get i
def rows : List (Row 2) := [
.switch [0,1] []
]
theorem rowOk : rows.all (Row.check gain 8) = true := by decide +kernel
def db0 : Database (Edge 2) := rowsAt 1 rows
def block0 : List (Step (Edge 2)) := [
⟨2,[],[1]⟩
]
theorem check0 : replay db0 block0 = true := by decide +kernel
theorem unsat (A : Edge 2 → Bool) (sat0 : allSat A db0) : False := by
  exact replay_sound check0 A sat0
def certificate : CertifiedSeed 8 :=
  ⟨weights, (by decide +kernel), eliminates_from_unsat gain 8 rows rowOk unsat⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end NineReducedH58Seed12

namespace D9ClippedH57Seed07
def weights : List ℕ := [4,4,3,3,2,2,1,1,1,1,1]
def gain (i : Fin 11) : ℕ := weights.get i
def rows : List (Row 11) := [
.triangle 0 1 2,
.triangle 0 1 3,
.triangle 0 1 4,
.triangle 0 1 5,
.triangle 0 2 3,
.triangle 0 2 4,
.triangle 0 2 5,
.triangle 0 2 6,
.triangle 0 3 4,
.triangle 0 3 5,
.triangle 0 3 6,
.triangle 0 4 5,
.triangle 0 4 6,
.triangle 0 5 6,
.triangle 1 2 3,
.triangle 1 2 4,
.triangle 1 2 5,
.triangle 1 2 6,
.triangle 1 3 4,
.triangle 1 3 5,
.triangle 1 3 6,
.triangle 1 4 5,
.triangle 1 4 6,
.triangle 1 5 6,
.triangle 2 3 4,
.triangle 2 4 5,
.switch [0,1,2] [(0,1),(0,2)],
.switch [0,1,2] [(0,1),(1,2)],
.switch [0,1,2] [(0,2),(1,2)],
.switch [0,1,3] [(0,1),(0,3)],
.switch [0,1,3] [(0,1),(1,3)],
.switch [0,1,3] [(0,3),(1,3)],
.switch [0,1,4] [(0,1),(0,4),(1,4)],
.switch [0,1,5] [(0,1),(0,5),(1,5)],
.switch [0,1,6] [(0,1),(0,6),(1,6)],
.switch [0,2,3] [(0,2),(0,3),(2,3)],
.switch [0,2,4] [(0,2),(0,4),(2,4)],
.switch [0,2,5] [(0,2),(0,5),(2,5)],
.switch [0,3,4] [(0,3),(0,4),(3,4)],
.switch [0,3,5] [(0,3),(0,5),(3,5)],
.switch [1,2,3] [(1,2),(1,3),(2,3)],
.switch [1,2,4] [(1,2),(1,4),(2,4)],
.switch [1,2,5] [(1,2),(1,5),(2,5)],
.switch [1,3,4] [(1,3),(1,4),(3,4)],
.switch [1,3,5] [(1,3),(1,5),(3,5)],
.switch [0,1,4,5] [(0,4),(0,5),(1,4),(1,5),(4,5)],
.switch [0,3,4,5] [(0,4),(0,5),(3,4),(3,5),(4,5)],
.switch [2,3,4,5] [(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)],
.switch [2,3,4,6] [(2,3),(2,4),(2,6),(3,4),(3,6),(4,6)],
.switch [2,3,5,6] [(2,3),(2,5),(2,6),(3,5),(3,6),(5,6)]
]
theorem rowOk : rows.all (Row.check gain 9) = true := by decide +kernel
def db0 : Database (Edge 11) := rowsAt 1 rows
def block0 : List (Step (Edge 11)) := [
⟨51,[((0,3),true),((1,4),false),((3,4),true)],[30,39,3]⟩,
⟨52,[((0,3),true),((0,5),true),((1,5),false)],[32,40,20]⟩,
⟨53,[((0,5),false),((1,3),true),((0,1),false)],[32,4,10,45]⟩,
⟨54,[((1,3),false),((1,4),false),((0,1),false)],[2,19,51]⟩,
⟨55,[((2,4),true),((0,4),true),((1,4),true),((0,1),false)],[37,42,1]⟩,
⟨56,[((0,2),true),((0,3),true),((1,3),false)],[29,36,15]⟩,
⟨57,[((1,5),false),((0,3),true),((0,1),false)],[4,52]⟩,
⟨58,[((1,3),false),((1,4),true),((0,1),false)],[2,56,1,42,6,57,43,26,7,46]⟩,
⟨59,[((1,4),true),((0,1),false)],[58,32,53,44,9,55,25,41,1,38,26,17,46]⟩,
⟨60,[((1,2),false),((0,1),false)],[59,3,1,16,37]⟩,
⟨61,[((1,4),false),((0,1),false)],[54,32,60,29,41,5]⟩,
⟨62,[((0,1),false)],[59,61]⟩,
⟨63,[((0,2),true)],[62,27]⟩,
⟨64,[((1,2),true)],[62,28]⟩,
⟨65,[((0,3),true)],[62,30]⟩,
⟨66,[((1,3),true)],[62,31]⟩,
⟨67,[((2,3),false)],[63,65,5]⟩,
⟨68,[((0,6),false),((0,5),false)],[65,63,67,10,7,14,11,8,50]⟩,
⟨69,[((1,6),false),((1,4),false)],[66,64,67,16,19,23,21,18,49]⟩,
⟨70,[((1,4),false)],[64,65,63,67,62,66,19,16,69,35,11,8,68,49,34,22,20,47,13]⟩,
⟨71,[((0,4),true)],[70,62,33]⟩,
⟨72,[((3,4),false)],[71,65,9]⟩,
⟨73,[((2,4),false)],[71,63,6]⟩,
⟨74,[((0,6),false)],[71,65,63,73,72,67,13,11,8,49]⟩,
⟨75,[((1,6),true)],[74,62,35]⟩,
⟨76,[((3,6),false)],[75,66,21]⟩,
⟨77,[((2,6),false)],[75,64,18]⟩,
⟨78,[((1,5),false)],[66,75,64,77,76,67,20,24,17,50]⟩,
⟨79,[((0,5),true)],[78,62,34]⟩,
⟨80,[((4,5),false)],[79,71,12]⟩,
⟨81,[((2,5),false)],[79,63,7]⟩,
⟨82,[((3,5),false)],[79,65,10]⟩,
⟨83,[],[82,80,73,72,67,81,48]⟩
]
theorem check0 : replay db0 block0 = true := by decide +kernel
theorem unsat (A : Edge 11 → Bool) (sat0 : allSat A db0) : False := by
  exact replay_sound check0 A sat0
def certificate : CertifiedSeed 9 :=
  ⟨weights, (by decide +kernel), eliminates_from_unsat gain 9 rows rowOk unsat⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end D9ClippedH57Seed07

namespace D9ClippedH57Seed10
def weights : List ℕ := [4,4,3,3,3,1,1,1,1,1,1]
def gain (i : Fin 11) : ℕ := weights.get i
def rows : List (Row 11) := [
.triangle 0 1 2,
.triangle 0 1 3,
.triangle 0 1 4,
.triangle 0 2 3,
.triangle 0 2 4,
.triangle 0 3 4,
.triangle 1 2 3,
.triangle 1 2 4,
.triangle 1 3 4,
.triangle 2 3 4,
.switch [0,1,2] [(0,1),(1,2)],
.switch [0,1,2] [(0,2),(1,2)],
.switch [0,1,3] [(0,1),(1,3)],
.switch [0,1,3] [(0,3),(1,3)],
.switch [0,1,4] [(0,1),(1,4)],
.switch [0,1,4] [(0,4),(1,4)],
.switch [0,2,3] [(0,2),(0,3),(2,3)],
.switch [0,2,4] [(0,2),(0,4),(2,4)],
.switch [0,3,4] [(0,3),(0,4),(3,4)],
.switch [1,2,3] [(1,2),(1,3),(2,3)],
.switch [1,2,4] [(1,2),(1,4),(2,4)],
.switch [1,3,4] [(1,3),(1,4),(3,4)],
.switch [2,3,4] [(2,3),(2,4),(3,4)]
]
theorem rowOk : rows.all (Row.check gain 9) = true := by decide +kernel
def db0 : Database (Edge 11) := rowsAt 1 rows
def block0 : List (Step (Edge 11)) := [
⟨24,[((1,4),true),((2,4),true),((3,4),true)],[23,21,22,7]⟩,
⟨25,[((1,3),false),((2,4),true),((3,4),true)],[24,23,7,11,3,2,19]⟩,
⟨26,[((2,4),true),((3,4),true)],[23,24,25,13,14,3,4,18]⟩,
⟨27,[((1,4),false),((3,4),true)],[26,8,11,12,3,19,2,4,20]⟩,
⟨28,[((3,4),true)],[26,27,15,16,22,5,2,12,17,7]⟩,
⟨29,[((2,4),false),((0,4),false)],[28,6,10,5,17]⟩,
⟨30,[((1,4),true)],[28,15,16,6,14,29,21,1,7,17]⟩,
⟨31,[((1,3),false)],[30,28,9]⟩,
⟨32,[((0,1),true)],[31,13]⟩,
⟨33,[((0,3),true)],[31,14]⟩,
⟨34,[((0,4),false)],[32,30,3]⟩,
⟨35,[((0,2),false)],[32,33,31,1,4,20]⟩,
⟨36,[((1,2),true)],[35,12]⟩,
⟨37,[((2,4),true)],[35,34,18]⟩,
⟨38,[],[36,37,30,8]⟩
]
theorem check0 : replay db0 block0 = true := by decide +kernel
theorem unsat (A : Edge 11 → Bool) (sat0 : allSat A db0) : False := by
  exact replay_sound check0 A sat0
def certificate : CertifiedSeed 9 :=
  ⟨weights, (by decide +kernel), eliminates_from_unsat gain 9 rows rowOk unsat⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end D9ClippedH57Seed10

namespace D9ClippedH57Seed30
def weights : List ℕ := [5,4,3,2,2,1,1,1,1,1,1,1]
def gain (i : Fin 12) : ℕ := weights.get i
def rows : List (Row 12) := [
.triangle 0 1 2,
.triangle 0 1 3,
.triangle 0 1 4,
.triangle 0 1 5,
.triangle 0 1 7,
.triangle 0 1 11,
.triangle 0 2 3,
.triangle 0 2 4,
.triangle 0 3 4,
.triangle 0 3 5,
.triangle 0 3 7,
.triangle 0 3 11,
.triangle 0 4 5,
.triangle 0 4 7,
.triangle 0 4 11,
.triangle 1 2 3,
.triangle 1 2 4,
.triangle 1 2 5,
.triangle 1 2 7,
.triangle 1 2 11,
.triangle 1 3 4,
.triangle 1 4 11,
.triangle 2 3 5,
.triangle 2 4 5,
.triangle 2 4 11,
.triangle 2 5 11,
.triangle 2 7 11,
.triangle 4 5 11,
.switch [0,1] [(0,1)],
.switch [0,1,2] [(0,2),(1,2)],
.switch [0,1,3] [(0,3),(1,3)],
.switch [0,1,4] [(0,4),(1,4)],
.switch [0,2,3] [(0,2),(0,3),(2,3)],
.switch [0,2,4] [(0,2),(0,4),(2,4)],
.switch [0,2,5] [(0,2),(0,5),(2,5)],
.switch [0,2,7] [(0,2),(0,7),(2,7)],
.switch [0,2,11] [(0,2),(0,11),(2,11)],
.switch [0,3,4] [(0,3),(0,4),(3,4)],
.switch [1,2,3] [(1,2),(1,3),(2,3)],
.switch [1,2,4] [(1,2),(1,4),(2,4)],
.switch [0,1,5,11] [(0,5),(0,11),(1,5),(1,11),(5,11)],
.switch [0,1,7,11] [(0,7),(0,11),(1,7),(1,11),(7,11)],
.switch [0,2,4,11] [(0,2),(0,11),(2,4),(2,11),(4,11)],
.switch [1,2,3,4] [(1,3),(1,4),(2,3),(2,4),(3,4)],
.switch [1,3,4,5] [(1,3),(1,4),(1,5),(3,4),(3,5),(4,5)],
.switch [1,3,4,7] [(1,3),(1,4),(1,7),(3,4),(3,7),(4,7)],
.switch [1,3,4,11] [(1,3),(1,4),(1,11),(3,4),(3,11),(4,11)]
]
theorem rowOk : rows.all (Row.check gain 9) = true := by decide +kernel
def db0 : Database (Edge 12) := rowsAt 1 rows
def block0 : List (Step (Edge 12)) := [
⟨48,[((1,11),false),((2,11),false),((4,11),false)],[25,20,22,40]⟩,
⟨49,[((1,4),true),((2,4),true),((2,3),true),((3,4),true)],[29,40,44,1,2,33]⟩,
⟨50,[((2,4),true),((2,3),true),((3,4),true)],[29,49,3,34,38,1,2,39]⟩,
⟨51,[((0,4),true),((2,4),true),((3,4),true)],[50,34,38,7]⟩,
⟨52,[((3,4),true),((0,5),false),((1,4),true),((2,4),true),((4,5),true)],[29,4,40,50,16,31,45,10]⟩,
⟨53,[((1,4),true),((2,4),true),((4,11),false),((5,11),false)],[29,28,32,40,15,1,37,26,35,52,9,31,33,16]⟩,
⟨54,[((2,4),true),((4,11),false),((5,11),false)],[29,53,3,34,51,1,21,31,39,7]⟩,
⟨55,[((1,4),false),((2,4),true)],[29,3,34,51,1,21,31,39,7]⟩,
⟨56,[((0,3),true),((1,2),false)],[29,1,31,33,16]⟩,
⟨57,[((4,5),true),((2,4),true)],[29,55,32,40,56,9,2,44,1,52,35,23,18,45]⟩,
⟨58,[((2,4),true),((4,11),true),((5,11),false)],[29,55,32,40,1,56,2,9,57,13,35,26,37,6,12,47]⟩,
⟨59,[((4,5),false),((0,4),false),((2,4),false)],[8,13,24,35]⟩,
⟨60,[((0,11),false),((0,3),false),((1,4),true),((4,11),true)],[29,32,9,2,6,12,47]⟩,
⟨61,[((1,4),true),((4,11),true),((5,11),false)],[29,58,32,8,30,56,2,9,59,60,37,26,35,4,10,45]⟩,
⟨62,[((0,3),false),((1,2),true)],[29,30,2,7,39]⟩,
⟨63,[((1,4),false),((2,4),false)],[29,17,3,62,31,38,21]⟩,
⟨64,[((4,11),true),((5,11),false)],[58,61,63]⟩,
⟨65,[((1,4),false)],[63,55]⟩,
⟨66,[((0,4),true)],[65,32]⟩,
⟨67,[((2,4),true),((4,11),true),((5,11),true)],[66,29,65,57,40,13,1,56,35,60,18,43,41,20]⟩,
⟨68,[((2,4),false),((4,11),false)],[66,15,25,8,37]⟩,
⟨69,[((4,11),false)],[65,66,29,68,15,54,57,40,13,1,35,37,18,48,41]⟩,
⟨70,[((5,11),false)],[69,64]⟩,
⟨71,[((2,4),true)],[69,70,67]⟩,
⟨72,[((0,2),false)],[71,66,8]⟩,
⟨73,[((1,2),true)],[72,30]⟩,
⟨74,[((0,3),true)],[73,56]⟩,
⟨75,[((1,3),false)],[74,29,2]⟩,
⟨76,[((3,4),false)],[74,66,9]⟩,
⟨77,[((0,11),false)],[74,65,69,60]⟩,
⟨78,[((2,11),true)],[77,72,37]⟩,
⟨79,[((1,11),false)],[78,73,20]⟩,
⟨80,[((0,7),false)],[29,66,74,76,75,65,5,14,11,46]⟩,
⟨81,[((2,7),true)],[80,72,36]⟩,
⟨82,[((7,11),false)],[81,78,27]⟩,
⟨83,[((1,7),false)],[81,73,19]⟩,
⟨84,[],[83,82,77,79,80,42]⟩
]
theorem check0 : replay db0 block0 = true := by decide +kernel
theorem unsat (A : Edge 12 → Bool) (sat0 : allSat A db0) : False := by
  exact replay_sound check0 A sat0
def certificate : CertifiedSeed 9 :=
  ⟨weights, (by decide +kernel), eliminates_from_unsat gain 9 rows rowOk unsat⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end D9ClippedH57Seed30

namespace D9ClippedH57Seed35
def weights : List ℕ := [6,3,3,2,2,1,1,1,1,1,1]
def gain (i : Fin 11) : ℕ := weights.get i
def rows : List (Row 11) := [
.triangle 0 1 2,
.triangle 0 1 3,
.triangle 0 1 4,
.triangle 0 1 8,
.triangle 0 1 10,
.triangle 0 2 3,
.triangle 0 2 4,
.triangle 0 2 8,
.triangle 0 2 10,
.triangle 0 3 4,
.triangle 0 3 8,
.triangle 0 3 10,
.triangle 0 4 10,
.triangle 1 3 4,
.triangle 1 3 10,
.triangle 1 4 8,
.triangle 1 4 10,
.triangle 2 3 10,
.triangle 2 4 8,
.triangle 2 4 10,
.triangle 3 4 10,
.switch [0,1] [(0,1)],
.switch [0,2] [(0,2)],
.switch [0,1,3] [(0,3),(1,3)],
.switch [0,1,4] [(0,4),(1,4)],
.switch [0,2,3] [(0,3),(2,3)],
.switch [0,2,4] [(0,4),(2,4)],
.switch [0,3,4] [(0,3),(0,4),(3,4)],
.switch [0,3,10] [(0,3),(0,10),(3,10)],
.switch [0,4,8] [(0,4),(0,8),(4,8)],
.switch [0,4,10] [(0,4),(0,10),(4,10)],
.switch [0,1,2,8] [(0,8),(1,2),(1,8),(2,8)],
.switch [0,1,2,10] [(0,10),(1,2),(1,10),(2,10)],
.switch [1,2,3,4] [(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)],
.switch [1,2,3,8] [(1,2),(1,3),(1,8),(2,3),(2,8),(3,8)],
.switch [1,2,3,10] [(1,2),(1,3),(1,10),(2,3),(2,10),(3,10)],
.switch [1,2,4,10] [(1,2),(1,4),(1,10),(2,4),(2,10),(4,10)]
]
theorem rowOk : rows.all (Row.check gain 9) = true := by decide +kernel
def db0 : Database (Edge 11) := rowsAt 1 rows
def block0 : List (Step (Edge 11)) := [
⟨38,[((1,2),false)],[23,22,1]⟩,
⟨39,[((0,8),true),((1,8),true),((2,8),true)],[38,32]⟩,
⟨40,[((0,10),true),((1,10),true),((2,10),true)],[38,33]⟩,
⟨41,[((1,3),true),((1,4),true),((2,3),true),((2,4),true),((3,4),true)],[38,34]⟩,
⟨42,[((1,3),true),((1,8),true),((2,3),true),((2,8),true),((3,8),true)],[38,35]⟩,
⟨43,[((1,3),true),((1,10),true),((2,3),true),((2,10),true),((3,10),true)],[38,36]⟩,
⟨44,[((1,4),true),((1,10),true),((2,4),true),((2,10),true),((4,10),true)],[38,37]⟩,
⟨45,[((2,10),false),((3,10),false),((4,10),false)],[22,21,18,20,26,27,2,3,41]⟩,
⟨46,[((2,4),true),((3,10),false),((4,10),false)],[22,23,45,21,27,3,13,40,15,24,41,6]⟩,
⟨47,[((3,10),false),((4,10),false)],[23,21,45,46,7,25,28,17,12,40]⟩,
⟨48,[((0,4),false),((3,4),true),((4,10),false)],[22,23,47,3,7,13,29,2,6,41]⟩,
⟨49,[((0,10),true),((0,3),true)],[26,24,29,15,18,40]⟩,
⟨50,[((0,10),false),((0,4),false),((4,10),true)],[22,23,7,3,5,9,44]⟩,
⟨51,[((0,4),false),((4,10),true)],[22,23,3,7,50,49,2,6,10,41]⟩,
⟨52,[((0,4),true),((0,10),true)],[22,23,49,6,2,25,27,31,47,17,20,43]⟩,
⟨53,[((0,3),false),((0,4),false)],[10,51,48]⟩,
⟨54,[((0,10),true)],[49,52,53]⟩,
⟨55,[((0,4),false)],[54,13,51]⟩,
⟨56,[((1,4),true)],[55,25]⟩,
⟨57,[((2,4),true)],[55,27]⟩,
⟨58,[((0,8),true)],[55,56,57,30,16,19,39]⟩,
⟨59,[((1,8),false)],[58,22,4]⟩,
⟨60,[((2,8),false)],[58,23,8]⟩,
⟨61,[((0,3),true)],[55,56,24,28,14]⟩,
⟨62,[((1,3),false)],[61,22,2]⟩,
⟨63,[((2,3),false)],[61,23,6]⟩,
⟨64,[((3,8),false)],[61,58,11]⟩,
⟨65,[],[63,62,59,60,64,42]⟩
]
theorem check0 : replay db0 block0 = true := by decide +kernel
theorem unsat (A : Edge 11 → Bool) (sat0 : allSat A db0) : False := by
  exact replay_sound check0 A sat0
def certificate : CertifiedSeed 9 :=
  ⟨weights, (by decide +kernel), eliminates_from_unsat gain 9 rows rowOk unsat⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end D9ClippedH57Seed35

namespace D9ClippedH57Seed38
def weights : List ℕ := [6,4,3,1,1,1,1,1,1,1,1]
def gain (i : Fin 11) : ℕ := weights.get i
def rows : List (Row 11) := [
.triangle 0 1 2,
.switch [0,1] [(0,1)],
.switch [0,2] [(0,2)],
.switch [0,1,2] [(1,2)]
]
theorem rowOk : rows.all (Row.check gain 9) = true := by decide +kernel
def db0 : Database (Edge 11) := rowsAt 1 rows
def block0 : List (Step (Edge 11)) := [
⟨5,[((1,2),false)],[3,2,1]⟩,
⟨6,[],[5,4]⟩
]
theorem check0 : replay db0 block0 = true := by decide +kernel
theorem unsat (A : Edge 11 → Bool) (sat0 : allSat A db0) : False := by
  exact replay_sound check0 A sat0
def certificate : CertifiedSeed 9 :=
  ⟨weights, (by decide +kernel), eliminates_from_unsat gain 9 rows rowOk unsat⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end D9ClippedH57Seed38

namespace D9ClippedH59Seed00
def weights : List ℕ := [5,2,2,2,2,2,1,1,1,1,1]
def gain (i : Fin 11) : ℕ := weights.get i
def rows : List (Row 11) := [
.triangle 0 1 2,
.triangle 0 1 3,
.triangle 0 1 4,
.triangle 0 2 3,
.triangle 0 2 4,
.triangle 0 3 4,
.switch [0,1] [(0,1)],
.switch [0,2] [(0,2)],
.switch [0,3] [(0,3)],
.switch [0,4] [(0,4)],
.switch [1,2,3,4] [(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
]
theorem rowOk : rows.all (Row.check gain 7) = true := by decide +kernel
def db0 : Database (Edge 11) := rowsAt 1 rows
def block0 : List (Step (Edge 11)) := [
⟨12,[((1,2),false)],[8,7,1]⟩,
⟨13,[((1,3),false)],[9,7,2]⟩,
⟨14,[((2,3),false)],[9,8,4]⟩,
⟨15,[((1,4),false)],[10,7,3]⟩,
⟨16,[((2,4),false)],[10,8,5]⟩,
⟨17,[((3,4),false)],[10,9,6]⟩,
⟨18,[],[12,13,15,14,16,17,11]⟩
]
theorem check0 : replay db0 block0 = true := by decide +kernel
theorem unsat (A : Edge 11 → Bool) (sat0 : allSat A db0) : False := by
  exact replay_sound check0 A sat0
def certificate : CertifiedSeed 7 :=
  ⟨weights, (by decide +kernel), eliminates_from_unsat gain 7 rows rowOk unsat⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end D9ClippedH59Seed00

end Erdos23SwitchSat
