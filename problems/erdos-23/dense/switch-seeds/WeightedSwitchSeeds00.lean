import WeightedSwitchGraph

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace WeakH56Min00
def weights : List ℕ := [5,5,4]
def gain (i : Fin 3) : ℕ := weights.get i
def rows : List (Row 3) := [
.triangle 0 1 2,
.switch [0,1] [(0,1)],
.switch [0,1,2] [(0,2)],
.switch [0,1,2] [(1,2)]
]
theorem rowOk : rows.all (Row.check gain 10) = true := by decide +kernel
def db0 : Database (Edge 3) := rowsAt 1 rows
def block0 : List (Step (Edge 3)) := [
⟨5,[((1,2),false)],[3,2,1]⟩,
⟨6,[],[5,4]⟩
]
theorem check0 : replay db0 block0 = true := by decide +kernel
theorem unsat (A : Edge 3 → Bool) (sat0 : allSat A db0) : False := by
  exact replay_sound check0 A sat0
def certificate : CertifiedSeed 10 :=
  ⟨weights, (by decide +kernel), eliminates_from_unsat gain 10 rows rowOk unsat⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end WeakH56Min00

namespace WeakH57Min03
def weights : List ℕ := [6,5]
def gain (i : Fin 2) : ℕ := weights.get i
def rows : List (Row 2) := [
.switch [0,1] []
]
theorem rowOk : rows.all (Row.check gain 9) = true := by decide +kernel
def db0 : Database (Edge 2) := rowsAt 1 rows
def block0 : List (Step (Edge 2)) := [
⟨2,[],[1]⟩
]
theorem check0 : replay db0 block0 = true := by decide +kernel
theorem unsat (A : Edge 2 → Bool) (sat0 : allSat A db0) : False := by
  exact replay_sound check0 A sat0
def certificate : CertifiedSeed 9 :=
  ⟨weights, (by decide +kernel), eliminates_from_unsat gain 9 rows rowOk unsat⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end WeakH57Min03

namespace WeakH57Min00
def weights : List ℕ := [5,4,4]
def gain (i : Fin 3) : ℕ := weights.get i
def rows : List (Row 3) := [
.triangle 0 1 2,
.switch [0,1] [(0,1)],
.switch [0,2] [(0,2)],
.switch [0,1,2] [(1,2)]
]
theorem rowOk : rows.all (Row.check gain 9) = true := by decide +kernel
def db0 : Database (Edge 3) := rowsAt 1 rows
def block0 : List (Step (Edge 3)) := [
⟨5,[((1,2),false)],[3,2,1]⟩,
⟨6,[],[5,4]⟩
]
theorem check0 : replay db0 block0 = true := by decide +kernel
theorem unsat (A : Edge 3 → Bool) (sat0 : allSat A db0) : False := by
  exact replay_sound check0 A sat0
def certificate : CertifiedSeed 9 :=
  ⟨weights, (by decide +kernel), eliminates_from_unsat gain 9 rows rowOk unsat⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end WeakH57Min00

namespace WeakH58Min03
def weights : List ℕ := [4,3,3,3,2]
def gain (i : Fin 5) : ℕ := weights.get i
def rows : List (Row 5) := [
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
.switch [0,1,4] [(0,1),(0,4),(1,4)],
.switch [0,2,3] [(0,2),(2,3)],
.switch [0,2,3] [(0,3),(2,3)],
.switch [0,2,4] [(0,2),(0,4),(2,4)],
.switch [0,3,4] [(0,3),(0,4),(3,4)],
.switch [1,2,3] [(1,2),(1,3),(2,3)],
.switch [1,2,4] [(1,2),(1,4),(2,4)],
.switch [1,3,4] [(1,3),(1,4),(3,4)],
.switch [2,3,4] [(2,3),(2,4),(3,4)]
]
theorem rowOk : rows.all (Row.check gain 8) = true := by decide +kernel
def db0 : Database (Edge 5) := rowsAt 1 rows
def block0 : List (Step (Edge 5)) := [
⟨24,[((1,4),false),((2,4),false),((3,4),false)],[10,8,9,20]⟩,
⟨25,[((2,4),false),((3,4),false)],[10,16,17,5,24,15,1,2,20]⟩,
⟨26,[((1,4),true),((0,4),true),((0,2),false),((2,4),true)],[21,15,1]⟩,
⟨27,[((2,3),true),((3,4),false)],[25,16,17,6,26,9,13,20,1]⟩,
⟨28,[((1,4),false),((3,4),false)],[27,25,9,13,14,3,4,18]⟩,
⟨29,[((3,4),false)],[25,27,28,21,7,13,14,1,6,18]⟩,
⟨30,[((1,4),true),((2,4),true)],[29,23,21,22,7]⟩,
⟨31,[((1,3),false),((2,4),true)],[29,30,23,7,11,2,3,19]⟩,
⟨32,[((2,4),true)],[29,23,30,31,13,14,3,4,18]⟩,
⟨33,[((1,4),false),((2,3),false)],[32,29,8,11,12,3,4,19]⟩,
⟨34,[((1,3),false),((2,3),false)],[29,32,7,11,12,2,5,19]⟩,
⟨35,[((2,3),false)],[29,33,22,34]⟩,
⟨36,[((0,2),true)],[35,16]⟩,
⟨37,[((0,3),true)],[35,17]⟩,
⟨38,[((0,4),false)],[36,32,5]⟩,
⟨39,[((1,2),true)],[35,37,11,20,2]⟩,
⟨40,[((1,4),false)],[39,32,8]⟩,
⟨41,[((0,1),false)],[39,36,1]⟩,
⟨42,[],[41,40,38,15]⟩
]
theorem check0 : replay db0 block0 = true := by decide +kernel
theorem unsat (A : Edge 5 → Bool) (sat0 : allSat A db0) : False := by
  exact replay_sound check0 A sat0
def certificate : CertifiedSeed 8 :=
  ⟨weights, (by decide +kernel), eliminates_from_unsat gain 8 rows rowOk unsat⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end WeakH58Min03

namespace WeakH56Min12
def weights : List ℕ := [6,4,2,2,2,2]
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
.triangle 2 3 5,
.triangle 2 4 5,
.triangle 3 4 5,
.switch [0,1] [(0,1)],
.switch [0,1,2] [(0,2),(1,2)],
.switch [0,1,3] [(0,3),(1,3)],
.switch [0,1,4] [(0,4),(1,4)],
.switch [0,1,5] [(0,5),(1,5)],
.switch [0,2,3] [(0,2),(0,3),(2,3)],
.switch [0,2,4] [(0,2),(0,4),(2,4)],
.switch [0,2,5] [(0,2),(0,5),(2,5)],
.switch [0,3,4] [(0,3),(0,4),(3,4)],
.switch [0,3,5] [(0,3),(0,5),(3,5)],
.switch [0,4,5] [(0,4),(0,5),(4,5)],
.switch [1,2,3,4] [(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)],
.switch [1,2,3,5] [(1,2),(1,3),(1,5),(2,3),(2,5),(3,5)],
.switch [1,2,4,5] [(1,2),(1,4),(1,5),(2,4),(2,5),(4,5)],
.switch [1,3,4,5] [(1,3),(1,4),(1,5),(3,4),(3,5),(4,5)]
]
theorem rowOk : rows.all (Row.check gain 10) = true := by decide +kernel
def db0 : Database (Edge 6) := rowsAt 1 rows
def block0 : List (Step (Edge 6)) := [
⟨35,[((1,5),false),((2,5),false),((3,5),false),((4,5),false)],[18,17,19,13,15,16,31]⟩,
⟨36,[((2,5),false),((3,5),false),((4,5),false)],[17,35,24,7,9,25]⟩,
⟨37,[((0,5),false),((3,5),false),((4,5),false)],[19,9,10,28]⟩,
⟨38,[((3,5),false),((4,5),false)],[20,19,36,37,24,27,15,16,1,22,23,6,5,31]⟩,
⟨39,[((0,2),false),((0,3),false),((1,4),true)],[20,2,23,8,1,6,5,31]⟩,
⟨40,[((1,5),false),((4,5),false)],[20,38,16,4,29,39,21,27,13]⟩,
⟨41,[((2,5),false),((4,5),false)],[40,24,10,18,7,26]⟩,
⟨42,[((0,2),true),((0,4),true)],[23,21,26,12]⟩,
⟨43,[((0,3),false),((4,5),false)],[20,40,24,10,42,1,41,38,2,5,32]⟩,
⟨44,[((0,5),false),((4,5),false)],[10,23,43,22,28,14]⟩,
⟨45,[((4,5),false)],[40,24,44]⟩,
⟨46,[((0,4),true),((0,3),true)],[22,23,28,14]⟩,
⟨47,[((0,2),false),((0,5),false),((0,4),false)],[20,45,4,3,1,7,6,33]⟩,
⟨48,[((0,2),true),((0,3),true)],[22,21,25,11]⟩,
⟨49,[((0,3),true)],[22,46,48,47,24,29,15]⟩,
⟨50,[((1,3),false)],[49,20,2]⟩,
⟨51,[((0,5),true),((0,2),true)],[21,24,27,13]⟩,
⟨52,[((0,4),false)],[20,49,45,50,3,8,39,51,4,9,34]⟩,
⟨53,[((0,5),true)],[52,45,30]⟩,
⟨54,[((0,2),true)],[52,42]⟩,
⟨55,[((1,5),false)],[53,20,4]⟩,
⟨56,[((3,5),false)],[53,49,9]⟩,
⟨57,[((2,5),false)],[53,54,7]⟩,
⟨58,[((1,2),false)],[54,20,1]⟩,
⟨59,[((2,3),false)],[54,49,5]⟩,
⟨60,[],[59,58,55,50,57,56,32]⟩
]
theorem check0 : replay db0 block0 = true := by decide +kernel
theorem unsat (A : Edge 6 → Bool) (sat0 : allSat A db0) : False := by
  exact replay_sound check0 A sat0
def certificate : CertifiedSeed 10 :=
  ⟨weights, (by decide +kernel), eliminates_from_unsat gain 10 rows rowOk unsat⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end WeakH56Min12

namespace WeakH59Min00
def weights : List ℕ := [5,4]
def gain (i : Fin 2) : ℕ := weights.get i
def rows : List (Row 2) := [
.switch [0,1] []
]
theorem rowOk : rows.all (Row.check gain 7) = true := by decide +kernel
def db0 : Database (Edge 2) := rowsAt 1 rows
def block0 : List (Step (Edge 2)) := [
⟨2,[],[1]⟩
]
theorem check0 : replay db0 block0 = true := by decide +kernel
theorem unsat (A : Edge 2 → Bool) (sat0 : allSat A db0) : False := by
  exact replay_sound check0 A sat0
def certificate : CertifiedSeed 7 :=
  ⟨weights, (by decide +kernel), eliminates_from_unsat gain 7 rows rowOk unsat⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end WeakH59Min00

namespace WeakH58Min04
def weights : List ℕ := [5,3,2,2,2,2]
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
.triangle 2 3 5,
.triangle 2 4 5,
.triangle 3 4 5,
.switch [0,1] [(0,1)],
.switch [0,1,2] [(0,2),(1,2)],
.switch [0,1,3] [(0,3),(1,3)],
.switch [0,1,4] [(0,4),(1,4)],
.switch [0,1,5] [(0,5),(1,5)],
.switch [0,2,3] [(0,2),(0,3),(2,3)],
.switch [0,2,4] [(0,2),(0,4),(2,4)],
.switch [0,2,5] [(0,2),(0,5),(2,5)],
.switch [0,3,4] [(0,3),(0,4),(3,4)],
.switch [0,3,5] [(0,3),(0,5),(3,5)],
.switch [0,4,5] [(0,4),(0,5),(4,5)],
.switch [1,2,3,4] [(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)],
.switch [1,2,3,5] [(1,2),(1,3),(1,5),(2,3),(2,5),(3,5)],
.switch [1,2,4,5] [(1,2),(1,4),(1,5),(2,4),(2,5),(4,5)],
.switch [1,3,4,5] [(1,3),(1,4),(1,5),(3,4),(3,5),(4,5)]
]
theorem rowOk : rows.all (Row.check gain 8) = true := by decide +kernel
def db0 : Database (Edge 6) := rowsAt 1 rows
def block0 : List (Step (Edge 6)) := [
⟨35,[((1,5),false),((2,5),false),((3,5),false),((4,5),false)],[18,17,19,13,15,16,31]⟩,
⟨36,[((2,5),false),((3,5),false),((4,5),false)],[17,35,24,7,9,25]⟩,
⟨37,[((0,5),false),((3,5),false),((4,5),false)],[19,9,10,28]⟩,
⟨38,[((3,5),false),((4,5),false)],[20,19,36,37,24,27,15,16,1,22,23,6,5,31]⟩,
⟨39,[((0,2),false),((0,3),false),((1,4),true)],[20,2,23,8,1,6,5,31]⟩,
⟨40,[((1,5),false),((4,5),false)],[20,38,16,4,29,39,21,27,13]⟩,
⟨41,[((2,5),false),((4,5),false)],[40,24,10,18,7,26]⟩,
⟨42,[((0,2),true),((0,4),true)],[23,21,26,12]⟩,
⟨43,[((0,3),false),((4,5),false)],[20,40,24,10,42,1,41,38,2,5,32]⟩,
⟨44,[((0,5),false),((4,5),false)],[10,23,43,22,28,14]⟩,
⟨45,[((4,5),false)],[40,24,44]⟩,
⟨46,[((0,4),true),((0,3),true)],[22,23,28,14]⟩,
⟨47,[((0,2),false),((0,5),false),((0,4),false)],[20,45,4,3,1,7,6,33]⟩,
⟨48,[((0,2),true),((0,3),true)],[22,21,25,11]⟩,
⟨49,[((0,3),true)],[22,46,48,47,24,29,15]⟩,
⟨50,[((1,3),false)],[49,20,2]⟩,
⟨51,[((0,5),true),((0,2),true)],[21,24,27,13]⟩,
⟨52,[((0,4),false)],[20,49,45,50,3,8,39,51,4,9,34]⟩,
⟨53,[((0,5),true)],[52,45,30]⟩,
⟨54,[((0,2),true)],[52,42]⟩,
⟨55,[((1,5),false)],[53,20,4]⟩,
⟨56,[((3,5),false)],[53,49,9]⟩,
⟨57,[((2,5),false)],[53,54,7]⟩,
⟨58,[((1,2),false)],[54,20,1]⟩,
⟨59,[((2,3),false)],[54,49,5]⟩,
⟨60,[],[59,58,55,50,57,56,32]⟩
]
theorem check0 : replay db0 block0 = true := by decide +kernel
theorem unsat (A : Edge 6 → Bool) (sat0 : allSat A db0) : False := by
  exact replay_sound check0 A sat0
def certificate : CertifiedSeed 8 :=
  ⟨weights, (by decide +kernel), eliminates_from_unsat gain 8 rows rowOk unsat⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end WeakH58Min04

namespace WeakH56Min02
def weights : List ℕ := [4,4,4,4,2]
def gain (i : Fin 5) : ℕ := weights.get i
def rows : List (Row 5) := [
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
.switch [0,1,4] [(0,1),(0,4),(1,4)],
.switch [0,2,3] [(0,2),(2,3)],
.switch [0,2,3] [(0,3),(2,3)],
.switch [0,2,4] [(0,2),(0,4),(2,4)],
.switch [0,3,4] [(0,3),(0,4),(3,4)],
.switch [1,2,3] [(1,2),(1,3)],
.switch [1,2,3] [(1,2),(2,3)],
.switch [1,2,3] [(1,3),(2,3)],
.switch [1,2,4] [(1,2),(1,4),(2,4)],
.switch [1,3,4] [(1,3),(1,4),(3,4)],
.switch [2,3,4] [(2,3),(2,4),(3,4)]
]
theorem rowOk : rows.all (Row.check gain 10) = true := by decide +kernel
def db0 : Database (Edge 5) := rowsAt 1 rows
def block0 : List (Step (Edge 5)) := [
⟨26,[((2,4),false),((3,4),false)],[10,16,21,1,5,8,15]⟩,
⟨27,[((2,3),true),((3,4),false)],[16,17,21,22,1,6,9,15]⟩,
⟨28,[((1,2),false),((3,4),false)],[27,26,7,13,14,1,6,18]⟩,
⟨29,[((3,4),false)],[26,28,20,23,9]⟩,
⟨30,[((1,2),true),((1,4),false),((2,3),false)],[29,11,12,3,4,19]⟩,
⟨31,[((1,4),false),((2,3),false)],[30,7,8,13,1,3,18]⟩,
⟨32,[((2,3),false)],[29,31,24,7,11,12,23,2,5,19]⟩,
⟨33,[((0,2),true)],[32,16]⟩,
⟨34,[((1,2),true)],[32,21]⟩,
⟨35,[((2,4),true)],[32,29,25]⟩,
⟨36,[((0,1),false)],[33,34,1]⟩,
⟨37,[((0,4),false)],[33,35,5]⟩,
⟨38,[((1,4),false)],[35,34,8]⟩,
⟨39,[],[37,36,38,15]⟩
]
theorem check0 : replay db0 block0 = true := by decide +kernel
theorem unsat (A : Edge 5 → Bool) (sat0 : allSat A db0) : False := by
  exact replay_sound check0 A sat0
def certificate : CertifiedSeed 10 :=
  ⟨weights, (by decide +kernel), eliminates_from_unsat gain 10 rows rowOk unsat⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end WeakH56Min02

namespace WeakH58Min01
def weights : List ℕ := [4,4,4]
def gain (i : Fin 3) : ℕ := weights.get i
def rows : List (Row 3) := [
.triangle 0 1 2,
.switch [0,1] [(0,1)],
.switch [0,2] [(0,2)],
.switch [1,2] [(1,2)]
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
end WeakH58Min01

namespace WeakH56Min09
def weights : List ℕ := [4,3,3,3,3,3]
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
.switch [0,1,3,4] [(0,1),(0,4),(1,3),(1,4),(3,4)],
.switch [0,1,3,5] [(0,1),(0,5),(1,3),(1,5),(3,5)],
.switch [0,1,3,5] [(0,3),(0,5),(1,3),(1,5),(3,5)],
.switch [0,2,3,4] [(0,3),(0,4),(2,3),(2,4),(3,4)],
.switch [1,2,3,4] [(1,2),(1,3),(1,4),(2,3),(2,4)],
.switch [1,2,3,4] [(1,2),(1,3),(1,4),(2,3),(3,4)],
.switch [1,2,3,4] [(1,2),(1,3),(1,4),(2,4),(3,4)],
.switch [1,2,3,4] [(1,2),(1,3),(2,3),(2,4),(3,4)],
.switch [1,2,3,4] [(1,2),(1,4),(2,3),(2,4),(3,4)],
.switch [1,2,3,4] [(1,3),(1,4),(2,3),(2,4),(3,4)],
.switch [1,2,3,5] [(1,2),(1,3),(1,5),(2,3),(2,5)],
.switch [1,2,3,5] [(1,2),(1,3),(1,5),(2,3),(3,5)],
.switch [1,2,3,5] [(1,2),(1,3),(1,5),(2,5),(3,5)],
.switch [1,2,3,5] [(1,2),(1,3),(2,3),(2,5),(3,5)],
.switch [1,2,3,5] [(1,2),(1,5),(2,3),(2,5),(3,5)],
.switch [1,2,3,5] [(1,3),(1,5),(2,3),(2,5),(3,5)],
.switch [1,2,4,5] [(1,2),(1,4),(1,5),(2,4),(2,5)],
.switch [1,2,4,5] [(1,2),(1,4),(1,5),(2,4),(4,5)],
.switch [1,2,4,5] [(1,2),(1,4),(1,5),(2,5),(4,5)],
.switch [1,2,4,5] [(1,2),(1,4),(2,4),(2,5),(4,5)],
.switch [1,2,4,5] [(1,2),(1,5),(2,4),(2,5),(4,5)],
.switch [1,2,4,5] [(1,4),(1,5),(2,4),(2,5),(4,5)],
.switch [1,3,4,5] [(1,3),(1,4),(1,5),(3,4),(3,5)],
.switch [1,3,4,5] [(1,3),(1,4),(1,5),(3,4),(4,5)],
.switch [1,3,4,5] [(1,3),(1,4),(1,5),(3,5),(4,5)],
.switch [1,3,4,5] [(1,3),(1,4),(3,4),(3,5),(4,5)],
.switch [1,3,4,5] [(1,3),(1,5),(3,4),(3,5),(4,5)],
.switch [1,3,4,5] [(1,4),(1,5),(3,4),(3,5),(4,5)],
.switch [2,3,4,5] [(2,3),(2,4),(2,5),(3,4),(3,5)],
.switch [2,3,4,5] [(2,3),(2,4),(2,5),(3,4),(4,5)],
.switch [2,3,4,5] [(2,3),(2,4),(2,5),(3,5),(4,5)],
.switch [2,3,4,5] [(2,3),(2,4),(3,4),(3,5),(4,5)],
.switch [2,3,4,5] [(2,3),(2,5),(3,4),(3,5),(4,5)],
.switch [2,3,4,5] [(2,4),(2,5),(3,4),(3,5),(4,5)]
]
theorem rowOk : rows.all (Row.check gain 10) = true := by decide +kernel
def db0 : Database (Edge 6) := rowsAt 1 rows
def block0 : List (Step (Edge 6)) := [
⟨65,[((1,5),false),((2,4),true),((2,5),false),((3,4),true),((3,5),false)],[18,13,15,38]⟩,
⟨66,[((0,5),false),((2,5),false),((3,5),false)],[18,7,9,25]⟩,
⟨67,[((1,3),true),((0,1),false),((2,4),true),((2,3),true),((3,4),true)],[38,40,3,1,26]⟩,
⟨68,[((0,1),false),((2,4),true),((3,4),true),((2,3),true)],[67,2,25,34,1,3,39]⟩,
⟨69,[((2,5),false),((3,5),false),((4,5),false)],[20,18,19,65,66,24,68]⟩,
⟨70,[((1,5),false),((2,4),true),((2,3),true),((3,5),false),((4,5),false)],[20,15,16,40]⟩,
⟨71,[((2,4),true),((2,3),true),((3,5),false),((4,5),false)],[20,68,70,24,9,10,34]⟩,
⟨72,[((0,5),false),((3,5),false),((4,5),false)],[20,9,10,28]⟩,
⟨73,[((0,1),true),((0,4),true),((3,5),false),((4,5),false)],[72,20,24,15,16,31]⟩,
⟨74,[((2,3),true),((3,5),false),((4,5),false)],[69,72,27,20,71,6,73,1,28,2,41,36,16]⟩,
⟨75,[((0,1),false),((0,4),false),((0,2),false),((2,5),true),((3,4),true),((3,5),false)],[6,1,3,47,37,15]⟩,
⟨76,[((3,5),false),((4,5),false)],[20,69,72,27,74,5,28,75,24,22,15]⟩,
⟨77,[((0,2),false),((1,4),true),((1,5),false),((0,3),false),((0,4),false),((3,4),true),((3,5),true)],[5,6,39,59,13]⟩,
⟨78,[((0,1),true),((0,4),false),((3,4),true),((4,5),false)],[76,10,29,24,16,77,27,21,13]⟩,
⟨79,[((0,4),false),((3,4),true),((4,5),false)],[76,10,29,78,3,2,53,77,27,19,13,37]⟩,
⟨80,[((0,2),true),((0,5),true),((0,4),true),((4,5),false)],[26,27,19]⟩,
⟨81,[((1,5),false),((0,1),false),((3,4),true),((4,5),false)],[79,28,2,16,4,80,5,1,36]⟩,
⟨82,[((0,2),false),((1,5),true),((0,1),false),((0,3),false),((3,5),true)],[2,5,1,42]⟩,
⟨83,[((0,1),false),((3,4),true),((4,5),false)],[79,28,76,2,81,53,82,26,19,12,43]⟩,
⟨84,[((0,2),true),((0,1),true),((0,4),true)],[23,26,21,12]⟩,
⟨85,[((3,4),true),((4,5),false)],[76,79,28,83,23,16,24,84,5,7,59,45,12]⟩,
⟨86,[((0,1),true),((0,4),true),((4,5),false)],[85,76,23,84,14,16,22,32,5,7,46]⟩,
⟨87,[((1,4),false),((0,2),false),((0,1),false),((4,5),false)],[1,85,76,14,16,43,82,7,33]⟩,
⟨88,[((1,5),true),((0,2),false),((0,1),false),((4,5),false)],[87,1,85,76,82,29,7,45,47,17]⟩,
⟨89,[((0,2),false),((0,1),false),((4,5),false)],[76,1,87,88,4,29,5,2,35,44,19]⟩,
⟨90,[((0,4),true),((4,5),false)],[85,76,86,89,26,80,17,19,4,25,46,2]⟩,
⟨91,[((4,5),false)],[76,85,90,8,10,29]⟩,
⟨92,[((3,5),true),((2,3),false),((1,5),true),((1,4),true)],[91,58,55,17,11,48]⟩,
⟨93,[((2,3),false),((1,5),true),((1,4),true)],[91,92,18,49,52,11,17,54]⟩,
⟨94,[((1,5),true),((0,2),true),((0,1),false),((0,4),false)],[91,3,93,25,8,2,54]⟩,
⟨95,[((2,3),true),((0,2),true),((0,1),false),((0,4),false)],[94,4,27,13,3,25,8,2,36]⟩,
⟨96,[((0,2),true),((0,1),false),((0,4),false)],[91,3,94,4,27,95,18,29,8,2,56]⟩,
⟨97,[((2,3),false),((2,5),false),((0,2),false)],[7,5,18,29]⟩,
⟨98,[((0,1),false),((0,4),false)],[91,3,96,6,1,50,48,7,97,68,35,8,15,29]⟩,
⟨99,[((3,5),true),((0,3),true),((2,4),true),((0,2),false),((2,3),true)],[91,29,61,7]⟩,
⟨100,[((0,3),true),((2,4),true),((0,2),false),((1,4),true),((2,3),true),((0,1),true)],[91,22,99,15,24,52,66]⟩,
⟨101,[((0,2),false),((1,4),true),((2,3),true),((0,4),false)],[91,98,6,100,8,40,62,9,15,24]⟩,
⟨102,[((0,5),true),((0,2),true),((0,1),true)],[21,27,24,13]⟩,
⟨103,[((1,4),true),((2,3),true),((0,4),false)],[91,98,101,21,25,8,102,9,58,63,13]⟩,
⟨104,[((0,2),true),((2,3),true),((0,4),false)],[91,103,98,21,25,102,12,8,9,62]⟩,
⟨105,[((0,3),false),((2,3),true),((0,4),false)],[91,104,6,98,8,62,60,9,65,24]⟩,
⟨106,[((2,3),true),((0,4),false)],[91,98,103,104,6,105,22,99,14,15,60,24,7]⟩,
⟨107,[((1,3),false),((0,4),false)],[91,106,98,11,21,6,97,50,51,14,15,64]⟩,
⟨108,[((0,4),false)],[91,98,106,107,22,8,5,21,102,9,56,57,12,13,64]⟩,
⟨109,[((0,5),true)],[108,91,30]⟩,
⟨110,[((0,3),false),((2,3),false)],[91,109,108,5,9,26,84,17,4,2,57]⟩,
⟨111,[((0,1),false),((2,3),false)],[108,109,91,110,28,17,26,97,4,1,51]⟩,
⟨112,[((2,3),false)],[108,110,28,111,23,22,14]⟩,
⟨113,[((2,4),true),((0,1),true)],[108,91,112,109,84,7,23,61,60,9,14,22]⟩,
⟨114,[((0,3),true),((0,1),true)],[108,23,28,22,14]⟩,
⟨115,[((0,1),true)],[108,109,91,112,23,84,7,113,12,114,9,63,44,14]⟩,
⟨116,[((1,5),false)],[115,109,4]⟩,
⟨117,[((0,3),false)],[109,115,112,91,116,108,9,2,82,42,55,26,12]⟩,
⟨118,[((3,4),true)],[117,108,28]⟩,
⟨119,[((0,2),true)],[117,112,25]⟩,
⟨120,[((2,5),false)],[119,109,7]⟩,
⟨121,[((1,2),false)],[119,115,1]⟩,
⟨122,[((1,3),true)],[120,121,112,116,41]⟩,
⟨123,[((1,4),true)],[120,121,116,91,49]⟩,
⟨124,[],[122,123,118,14]⟩
]
theorem check0 : replay db0 block0 = true := by decide +kernel
theorem unsat (A : Edge 6 → Bool) (sat0 : allSat A db0) : False := by
  exact replay_sound check0 A sat0
def certificate : CertifiedSeed 10 :=
  ⟨weights, (by decide +kernel), eliminates_from_unsat gain 10 rows rowOk unsat⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end WeakH56Min09

end Erdos23SwitchSat
