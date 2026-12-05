import Erdos23PinnedH7D10GroupedWindow000
import Erdos23PinnedH7D10GroupedWindow012
import Erdos23PinnedH7D10GroupedWindow024
import Erdos23PinnedH7D10GroupedWindow036
import Erdos23PinnedH7D10GroupedWindow048
import Erdos23PinnedH7D10GroupedWindow060
import Erdos23PinnedH7D10GroupedWindow072
import Erdos23PinnedH7D10GroupedWindow084
import Erdos23PinnedH7D10GroupedWindow096
import Erdos23PinnedH7D10GroupedWindow108
import Erdos23PinnedH7D10GroupedWindow120
import Erdos23PinnedH7D10GroupedWindow132
import Erdos23PinnedH7D10GroupedWindow144
import Erdos23PinnedH7D10GroupedWindow156
import Erdos23PinnedH7D10GroupedWindow168
import Erdos23PinnedH7D10GroupedWindow180
import Erdos23PinnedH7D10GroupedWindow192
import Erdos23PinnedH7D10GroupedWindow204
import Erdos23PinnedH7D10GroupedWindow216
import Erdos23PinnedH7D10GroupedWindow228
import Erdos23PinnedH7D10GroupedWindow240
import Erdos23PinnedH7D10GroupedWindow252
import Erdos23PinnedH7D10GroupedWindow264
import Erdos23PinnedH7D10GroupedWindow276
import Erdos23PinnedH7D10GroupedWindow288
import Erdos23PinnedH7D10GroupedWindow300
import Erdos23PinnedH7D10GroupedWindow312
import Erdos23PinnedH7D10GroupedWindow324
import Erdos23PinnedH7D10GroupedWindow336
import Erdos23PinnedH7D10GroupedWindow348
import Erdos23PinnedH7D10GroupedWindow360
import Erdos23PinnedH7D10GroupedWindow372
import Erdos23PinnedH7D10GroupedWindow384
import Erdos23PinnedH7D10GroupedWindow396
import Erdos23PinnedH7D10GroupedWindow408
import Erdos23PinnedH7D10GroupedWindow420
import PinnedRootedCoverage
import TriangleFreeSevenRooted

namespace Erdos23PinnedH7D10Grouped

open Erdos23Enumeration Erdos23Finite

set_option maxRecDepth 15000
set_option maxHeartbeats 500000

def replayWords : List ℕ :=
  window000 ++ (
    window012 ++ (
      window024 ++ (
        window036 ++ (
        window048 ++ (
        window060 ++ (
        window072 ++ (
        window084 ++ (
        window096 ++ (
        window108 ++ (
        window120 ++ (
        window132 ++ (
        window144 ++ (
        window156 ++ (
        window168 ++ (
        window180 ++ (
        window192 ++ (
        window204 ++ (
        window216 ++ (
        window228 ++ (
        window240 ++ (
        window252 ++ (
        window264 ++ (
        window276 ++ (
        window288 ++ (
        window300 ++ (
        window312 ++ (
        window324 ++ (
        window336 ++ (
        window348 ++ (
        window360 ++ (
        window372 ++ (
        window384 ++ (
        window396 ++ (
        window408 ++ (
        window420)))))))))))))))))))))))))))))))))))

private theorem replayWords_eq : replayWords = TriangleFreeSevenRooted.targets.toList := by
  rfl

private theorem checkedAppend {xs ys : List ℕ}
    (left : ∀ w ∈ xs, score w < 0) (right : ∀ w ∈ ys, score w < 0)
    (w : ℕ) (hw : w ∈ xs ++ ys) : score w < 0 :=
  (List.mem_append.mp hw).elim (left w) (right w)

private theorem checkedReplayWords : ∀ w ∈ replayWords, score w < 0 :=
  checkedAppend checkedWindow000 <|
  checkedAppend checkedWindow012 <|
  checkedAppend checkedWindow024 <|
  checkedAppend checkedWindow036 <|
  checkedAppend checkedWindow048 <|
  checkedAppend checkedWindow060 <|
  checkedAppend checkedWindow072 <|
  checkedAppend checkedWindow084 <|
  checkedAppend checkedWindow096 <|
  checkedAppend checkedWindow108 <|
  checkedAppend checkedWindow120 <|
  checkedAppend checkedWindow132 <|
  checkedAppend checkedWindow144 <|
  checkedAppend checkedWindow156 <|
  checkedAppend checkedWindow168 <|
  checkedAppend checkedWindow180 <|
  checkedAppend checkedWindow192 <|
  checkedAppend checkedWindow204 <|
  checkedAppend checkedWindow216 <|
  checkedAppend checkedWindow228 <|
  checkedAppend checkedWindow240 <|
  checkedAppend checkedWindow252 <|
  checkedAppend checkedWindow264 <|
  checkedAppend checkedWindow276 <|
  checkedAppend checkedWindow288 <|
  checkedAppend checkedWindow300 <|
  checkedAppend checkedWindow312 <|
  checkedAppend checkedWindow324 <|
  checkedAppend checkedWindow336 <|
  checkedAppend checkedWindow348 <|
  checkedAppend checkedWindow360 <|
  checkedAppend checkedWindow372 <|
  checkedAppend checkedWindow384 <|
  checkedAppend checkedWindow396 <|
  checkedAppend checkedWindow408 <|
  checkedWindow420

theorem checked (word : ℕ) (hw : word ∈ TriangleFreeSevenRooted.targets.toList) : score word < 0 :=
  checkedReplayWords word (replayWords_eq.symm ▸ hw)

theorem eliminates {lo hi : ℕ} {A : AdjMatrix 25} (pivot : Fin 25)
    (bad : CutObstruction 25 lo hi A) (hd : degree A pivot = 10) : False := by
  apply pinnedCertificate_eliminates_at pivot (by decide) bad hd TriangleFreeSevenRooted.covered
    (groups.flatMap fun group => group.graphRows 25 lo hi 10)
  intro word hw
  rw [← score_eq lo hi word]
  exact checked word hw

end Erdos23PinnedH7D10Grouped

#print axioms Erdos23PinnedH7D10Grouped.eliminates
