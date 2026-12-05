import WeightedSwitchGraph

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0
namespace Min5ReducedH57Seed00
def weights : List ℕ := [6,3,3,3]
def gain (i : Fin 4) : ℕ := weights.get i
def rows : List (Row 4) := [
.triangle 0 1 2,
.triangle 0 1 3,
.triangle 0 2 3,
.switch [0,1] [(0,1)],
.switch [0,2] [(0,2)],
.switch [0,3] [(0,3)],
.switch [1,2,3] [(1,2),(1,3),(2,3)]
]
theorem rowOk : rows.all (Row.check gain 9) = true := by decide +kernel
def db0 : Database (Edge 4) := rowsAt 1 rows
def block0 : List (Step (Edge 4)) := [
⟨8,[((1,2),false)],[5,4,1]⟩,
⟨9,[((1,3),false)],[6,4,2]⟩,
⟨10,[((2,3),false)],[6,5,3]⟩,
⟨11,[],[8,9,10,7]⟩
]
theorem check0 : replay db0 block0 = true := by decide +kernel
theorem unsat (A : Edge 4 → Bool) (sat0 : allSat A db0) : False := by
  exact replay_sound check0 A sat0
def certificate : CertifiedSeed 9 :=
  ⟨weights, (by decide +kernel), eliminates_from_unsat gain 9 rows rowOk unsat⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end Min5ReducedH57Seed00


namespace Min5ReducedH58Seed02
def weights : List ℕ := [5,4,3]
def gain (i : Fin 3) : ℕ := weights.get i
def rows : List (Row 3) := [
.triangle 0 1 2,
.switch [0,1] [(0,1)],
.switch [0,2] [(0,2)],
.switch [0,1,2] [(1,2)]
]
theorem rowOk : rows.all (Row.check gain 8) = true := by decide +kernel
def db0 : Database (Edge 3) := rowsAt 1 rows
def block0 : List (Step (Edge 3)) := [
⟨5,[((1,2),false)],[3,2,1]⟩,
⟨6,[],[5,4]⟩
]
theorem check0 : replay db0 block0 = true := by decide +kernel
theorem unsat (A : Edge 3 → Bool) (sat0 : allSat A db0) : False := by
  exact replay_sound check0 A sat0
def certificate : CertifiedSeed 8 :=
  ⟨weights, (by decide +kernel), eliminates_from_unsat gain 8 rows rowOk unsat⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end Min5ReducedH58Seed02


namespace Min5ReducedH59Seed05
def weights : List ℕ := [5,3,2,2]
def gain (i : Fin 4) : ℕ := weights.get i
def rows : List (Row 4) := [
.triangle 0 1 2,
.triangle 0 1 3,
.triangle 0 2 3,
.switch [0,1] [(0,1)],
.switch [0,2] [(0,2)],
.switch [0,3] [(0,3)],
.switch [1,2,3] [(1,2),(1,3),(2,3)]
]
theorem rowOk : rows.all (Row.check gain 7) = true := by decide +kernel
def db0 : Database (Edge 4) := rowsAt 1 rows
def block0 : List (Step (Edge 4)) := [
⟨8,[((1,2),false)],[5,4,1]⟩,
⟨9,[((1,3),false)],[6,4,2]⟩,
⟨10,[((2,3),false)],[6,5,3]⟩,
⟨11,[],[8,9,10,7]⟩
]
theorem check0 : replay db0 block0 = true := by decide +kernel
theorem unsat (A : Edge 4 → Bool) (sat0 : allSat A db0) : False := by
  exact replay_sound check0 A sat0
def certificate : CertifiedSeed 7 :=
  ⟨weights, (by decide +kernel), eliminates_from_unsat gain 7 rows rowOk unsat⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end Min5ReducedH59Seed05


namespace Min5ReducedH60Seed07
def weights : List ℕ := [3,3,3]
def gain (i : Fin 3) : ℕ := weights.get i
def rows : List (Row 3) := [
.triangle 0 1 2,
.switch [0,1] [(0,1)],
.switch [0,2] [(0,2)],
.switch [1,2] [(1,2)]
]
theorem rowOk : rows.all (Row.check gain 6) = true := by decide +kernel
def db0 : Database (Edge 3) := rowsAt 1 rows
def block0 : List (Step (Edge 3)) := [
⟨5,[((1,2),false)],[3,2,1]⟩,
⟨6,[],[5,4]⟩
]
theorem check0 : replay db0 block0 = true := by decide +kernel
theorem unsat (A : Edge 3 → Bool) (sat0 : allSat A db0) : False := by
  exact replay_sound check0 A sat0
def certificate : CertifiedSeed 6 :=
  ⟨weights, (by decide +kernel), eliminates_from_unsat gain 6 rows rowOk unsat⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end Min5ReducedH60Seed07


namespace Min5ReducedH60Seed08
def weights : List ℕ := [4,2,2,2]
def gain (i : Fin 4) : ℕ := weights.get i
def rows : List (Row 4) := [
.triangle 0 1 2,
.triangle 0 1 3,
.triangle 0 2 3,
.switch [0,1] [(0,1)],
.switch [0,2] [(0,2)],
.switch [0,3] [(0,3)],
.switch [1,2,3] [(1,2),(1,3),(2,3)]
]
theorem rowOk : rows.all (Row.check gain 6) = true := by decide +kernel
def db0 : Database (Edge 4) := rowsAt 1 rows
def block0 : List (Step (Edge 4)) := [
⟨8,[((1,2),false)],[5,4,1]⟩,
⟨9,[((1,3),false)],[6,4,2]⟩,
⟨10,[((2,3),false)],[6,5,3]⟩,
⟨11,[],[8,9,10,7]⟩
]
theorem check0 : replay db0 block0 = true := by decide +kernel
theorem unsat (A : Edge 4 → Bool) (sat0 : allSat A db0) : False := by
  exact replay_sound check0 A sat0
def certificate : CertifiedSeed 6 :=
  ⟨weights, (by decide +kernel), eliminates_from_unsat gain 6 rows rowOk unsat⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end Min5ReducedH60Seed08


namespace Min5ReducedH60Seed09
def weights : List ℕ := [5,2,1,1,1,1]
def gain (i : Fin 6) : ℕ := weights.get i
def rows : List (Row 6) := [
.triangle 0 1 2,
.triangle 0 1 3,
.triangle 0 1 4,
.triangle 0 1 5,
.triangle 0 2 3,
.triangle 0 2 4,
.triangle 0 2 5,
.triangle 0 3 4,
.triangle 0 3 5,
.triangle 0 4 5,
.switch [0,1] [(0,1)],
.switch [0,2] [(0,2)],
.switch [0,3] [(0,3)],
.switch [0,4] [(0,4)],
.switch [0,5] [(0,5)],
.switch [1,2,3,4,5] [(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]
]
theorem rowOk : rows.all (Row.check gain 6) = true := by decide +kernel
def db0 : Database (Edge 6) := rowsAt 1 rows
def block0 : List (Step (Edge 6)) := [
⟨17,[((1,2),false)],[12,11,1]⟩,
⟨18,[((1,3),false)],[13,11,2]⟩,
⟨19,[((2,3),false)],[13,12,5]⟩,
⟨20,[((1,4),false)],[14,11,3]⟩,
⟨21,[((2,4),false)],[14,12,6]⟩,
⟨22,[((3,4),false)],[14,13,8]⟩,
⟨23,[((1,5),false)],[15,11,4]⟩,
⟨24,[((2,5),false)],[15,12,7]⟩,
⟨25,[((3,5),false)],[15,13,9]⟩,
⟨26,[((4,5),false)],[15,14,10]⟩,
⟨27,[],[17,18,20,23,19,21,24,22,25,26,16]⟩
]
theorem check0 : replay db0 block0 = true := by decide +kernel
theorem unsat (A : Edge 6 → Bool) (sat0 : allSat A db0) : False := by
  exact replay_sound check0 A sat0
def certificate : CertifiedSeed 6 :=
  ⟨weights, (by decide +kernel), eliminates_from_unsat gain 6 rows rowOk unsat⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end Min5ReducedH60Seed09


namespace Min5ReducedH61Seed10
def weights : List ℕ := [2,2,2,2,2,1]
def gain (i : Fin 6) : ℕ := weights.get i
def rows : List (Row 6) := [
.triangle 0 1 2,
.triangle 0 1 3,
.triangle 0 1 4,
.triangle 0 1 5,
.triangle 0 2 3,
.triangle 0 2 4,
.triangle 0 2 5,
.triangle 0 3 4,
.triangle 0 3 5,
.triangle 0 4 5,
.triangle 1 2 3,
.triangle 1 2 4,
.triangle 1 2 5,
.triangle 1 3 4,
.triangle 1 3 5,
.triangle 1 4 5,
.triangle 2 3 4,
.triangle 2 3 5,
.triangle 2 4 5,
.triangle 3 4 5,
.switch [0,1,2] [(0,1),(0,2),(1,2)],
.switch [0,1,3] [(0,1),(0,3),(1,3)],
.switch [0,1,4] [(0,1),(0,4),(1,4)],
.switch [0,1,5] [(0,1),(0,5),(1,5)],
.switch [0,2,3] [(0,2),(0,3),(2,3)],
.switch [0,2,4] [(0,2),(0,4),(2,4)],
.switch [0,2,5] [(0,2),(0,5),(2,5)],
.switch [0,3,4] [(0,3),(0,4),(3,4)],
.switch [0,3,5] [(0,3),(0,5),(3,5)],
.switch [0,4,5] [(0,4),(0,5),(4,5)],
.switch [1,2,3] [(1,2),(1,3),(2,3)],
.switch [1,2,4] [(1,2),(1,4),(2,4)],
.switch [1,2,5] [(1,2),(1,5),(2,5)],
.switch [1,3,4] [(1,3),(1,4),(3,4)],
.switch [1,3,5] [(1,3),(1,5),(3,5)],
.switch [1,4,5] [(1,4),(1,5),(4,5)],
.switch [2,3,4] [(2,3),(2,4),(3,4)],
.switch [2,3,5] [(2,3),(2,5),(3,5)],
.switch [2,4,5] [(2,4),(2,5),(4,5)],
.switch [3,4,5] [(3,4),(3,5),(4,5)]
]
theorem rowOk : rows.all (Row.check gain 5) = true := by decide +kernel
def db0 : Database (Edge 6) := rowsAt 1 rows
def block0 : List (Step (Edge 6)) := [
⟨41,[((2,5),false),((3,5),false),((4,5),false)],[20,18,19,37]⟩,
⟨42,[((1,5),false),((3,5),false),((4,5),false)],[20,15,16,34]⟩,
⟨43,[((0,5),false),((3,5),false),((4,5),false)],[20,9,10,28]⟩,
⟨44,[((3,5),false),((4,5),false)],[41,42,33,43,24,27,1]⟩,
⟨45,[((1,5),true),((0,5),true),((3,5),true)],[29,35,24,2]⟩,
⟨46,[((2,5),true),((0,5),true),((3,5),true)],[29,38,27,5]⟩,
⟨47,[((0,5),true),((4,5),false)],[44,45,16,46,19,13,32]⟩,
⟨48,[((2,5),false),((4,5),false)],[47,10,19,7,26]⟩,
⟨49,[((1,5),false),((4,5),false)],[47,10,16,4,23]⟩,
⟨50,[((4,5),false)],[44,48,38,49,35,33,11]⟩,
⟨51,[((2,5),true),((1,5),true)],[50,36,39,33,12]⟩,
⟨52,[((3,5),true),((1,5),true)],[50,36,40,35,14]⟩,
⟨53,[((1,5),true),((0,5),false)],[51,7,52,9,18,25]⟩,
⟨54,[((3,5),false),((0,5),false)],[53,4,9,15,22]⟩,
⟨55,[((2,5),false),((0,5),false)],[53,4,7,13,21]⟩,
⟨56,[((0,5),false)],[50,54,40,55,39,38,17]⟩,
⟨57,[((0,4),true)],[56,50,30]⟩,
⟨58,[((2,5),true)],[50,56,57,39,27,6]⟩,
⟨59,[((3,5),false),((1,5),false)],[58,13,15,18,31]⟩,
⟨60,[((3,5),true)],[50,56,57,40,29,8]⟩,
⟨61,[((1,5),false)],[60,59]⟩,
⟨62,[((1,4),true)],[61,50,36]⟩,
⟨63,[((0,1),true)],[61,56,24]⟩,
⟨64,[],[63,62,57,3]⟩
]
theorem check0 : replay db0 block0 = true := by decide +kernel
theorem unsat (A : Edge 6 → Bool) (sat0 : allSat A db0) : False := by
  exact replay_sound check0 A sat0
def certificate : CertifiedSeed 5 :=
  ⟨weights, (by decide +kernel), eliminates_from_unsat gain 5 rows rowOk unsat⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end Min5ReducedH61Seed10


namespace Min5ReducedH62Seed12
def weights : List ℕ := [2,2,2]
def gain (i : Fin 3) : ℕ := weights.get i
def rows : List (Row 3) := [
.triangle 0 1 2,
.switch [0,1] [(0,1)],
.switch [0,2] [(0,2)],
.switch [1,2] [(1,2)]
]
theorem rowOk : rows.all (Row.check gain 4) = true := by decide +kernel
def db0 : Database (Edge 3) := rowsAt 1 rows
def block0 : List (Step (Edge 3)) := [
⟨5,[((1,2),false)],[3,2,1]⟩,
⟨6,[],[5,4]⟩
]
theorem check0 : replay db0 block0 = true := by decide +kernel
theorem unsat (A : Edge 3 → Bool) (sat0 : allSat A db0) : False := by
  exact replay_sound check0 A sat0
def certificate : CertifiedSeed 4 :=
  ⟨weights, (by decide +kernel), eliminates_from_unsat gain 4 rows rowOk unsat⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end Min5ReducedH62Seed12


end Erdos23SwitchSat
