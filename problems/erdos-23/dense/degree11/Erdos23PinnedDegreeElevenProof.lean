import Erdos23PinnedDegreeElevenHosts0
import Erdos23PinnedDegreeElevenHosts1
import Erdos23PinnedDegreeElevenHosts2
import Erdos23PinnedDegreeElevenHosts3
import Erdos23PinnedDegreeElevenHosts4
import Erdos23PinnedDegreeElevenHosts5
import Erdos23PinnedDegreeElevenHosts6
import Erdos23PinnedDegreeElevenHosts7
import Erdos23PinnedDegreeElevenHosts8
import Erdos23PinnedDegreeElevenHosts9
import Erdos23PinnedDegreeElevenHosts10
import Erdos23PinnedDegreeElevenHosts11
import Erdos23PinnedDegreeElevenHosts12
import Erdos23PinnedDegreeElevenHosts13
import Erdos23PinnedDegreeElevenHosts14
import Erdos23PinnedDegreeElevenHosts15
import Erdos23PinnedDegreeElevenHosts16
import Erdos23PinnedDegreeElevenHosts17
import Erdos23PinnedDegreeElevenHosts18
import TriangleFreeSixRooted
import PinnedRootedCoverage
import Mathlib.Tactic.FinCases

namespace Erdos23PinnedDegreeEleven
open Erdos23Enumeration TriangleFreeSixRooted

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem checked (i : Fin targets.size) : score targets[i.val] < 0 := by
  fin_cases i
  · change score 0 < 0
    exact checked0
  · change score 1 < 0
    exact checked1
  · change score 3 < 0
    exact checked2
  · change score 5 < 0
    exact checked3
  · change score 11 < 0
    exact checked4
  · change score 21 < 0
    exact checked5
  · change score 37 < 0
    exact checked6
  · change score 75 < 0
    exact checked7
  · change score 149 < 0
    exact checked8
  · change score 293 < 0
    exact checked9
  · change score 549 < 0
    exact checked10
  · change score 1099 < 0
    exact checked11
  · change score 2051 < 0
    exact checked12
  · change score 2059 < 0
    exact checked13
  · change score 2123 < 0
    exact checked14
  · change score 2197 < 0
    exact checked15
  · change score 2339 < 0
    exact checked16
  · change score 2563 < 0
    exact checked17
  · change score 2691 < 0
    exact checked18
  · change score 2819 < 0
    exact checked19
  · change score 4117 < 0
    exact checked20
  · change score 4227 < 0
    exact checked21
  · change score 4245 < 0
    exact checked22
  · change score 4355 < 0
    exact checked23
  · change score 4387 < 0
    exact checked24
  · change score 4389 < 0
    exact checked25
  · change score 6147 < 0
    exact checked26
  · change score 6155 < 0
    exact checked27
  · change score 6219 < 0
    exact checked28
  · change score 6275 < 0
    exact checked29
  · change score 6283 < 0
    exact checked30
  · change score 6419 < 0
    exact checked31
  · change score 6435 < 0
    exact checked32
  · change score 6531 < 0
    exact checked33
  · change score 6547 < 0
    exact checked34
  · change score 6579 < 0
    exact checked35
  · change score 6656 < 0
    exact checked36
  · change score 6659 < 0
    exact checked37
  · change score 6667 < 0
    exact checked38
  · change score 6787 < 0
    exact checked39
  · change score 6931 < 0
    exact checked40
  · change score 7043 < 0
    exact checked41
  · change score 8459 < 0
    exact checked42
  · change score 8469 < 0
    exact checked43
  · change score 8485 < 0
    exact checked44
  · change score 8715 < 0
    exact checked45
  · change score 8725 < 0
    exact checked46
  · change score 8741 < 0
    exact checked47
  · change score 10243 < 0
    exact checked48
  · change score 10755 < 0
    exact checked49
  · change score 12309 < 0
    exact checked50
  · change score 12437 < 0
    exact checked51
  · change score 12565 < 0
    exact checked52
  · change score 12928 < 0
    exact checked53
  · change score 12931 < 0
    exact checked54
  · change score 12939 < 0
    exact checked55
  · change score 13059 < 0
    exact checked56
  · change score 13067 < 0
    exact checked57
  · change score 13077 < 0
    exact checked58
  · change score 14339 < 0
    exact checked59
  · change score 14347 < 0
    exact checked60
  · change score 14411 < 0
    exact checked61
  · change score 14467 < 0
    exact checked62
  · change score 14475 < 0
    exact checked63
  · change score 14731 < 0
    exact checked64
  · change score 14851 < 0
    exact checked65
  · change score 14979 < 0
    exact checked66
  · change score 15104 < 0
    exact checked67
  · change score 15232 < 0
    exact checked68
  · change score 15235 < 0
    exact checked69
  · change score 15243 < 0
    exact checked70
  · change score 16384 < 0
    exact checked71
  · change score 16385 < 0
    exact checked72
  · change score 16387 < 0
    exact checked73
  · change score 16389 < 0
    exact checked74
  · change score 16395 < 0
    exact checked75
  · change score 16405 < 0
    exact checked76
  · change score 16416 < 0
    exact checked77
  · change score 16417 < 0
    exact checked78
  · change score 16421 < 0
    exact checked79
  · change score 16933 < 0
    exact checked80
  · change score 18443 < 0
    exact checked81
  · change score 18723 < 0
    exact checked82
  · change score 19203 < 0
    exact checked83
  · change score 20501 < 0
    exact checked84
  · change score 20611 < 0
    exact checked85
  · change score 22539 < 0
    exact checked86
  · change score 23040 < 0
    exact checked87
  · change score 23051 < 0
    exact checked88
  · change score 24576 < 0
    exact checked89
  · change score 24577 < 0
    exact checked90
  · change score 24579 < 0
    exact checked91
  · change score 24581 < 0
    exact checked92
  · change score 24832 < 0
    exact checked93
  · change score 24833 < 0
    exact checked94
  · change score 24843 < 0
    exact checked95
  · change score 24852 < 0
    exact checked96
  · change score 24853 < 0
    exact checked97
  · change score 24864 < 0
    exact checked98
  · change score 24865 < 0
    exact checked99
  · change score 24869 < 0
    exact checked100
  · change score 26627 < 0
    exact checked101
  · change score 26915 < 0
    exact checked102
  · change score 28672 < 0
    exact checked103
  · change score 28673 < 0
    exact checked104
  · change score 28693 < 0
    exact checked105
  · change score 28821 < 0
    exact checked106
  · change score 30720 < 0
    exact checked107
  · change score 30723 < 0
    exact checked108
  · change score 30731 < 0
    exact checked109
  · change score 30795 < 0
    exact checked110

theorem eliminates {A : AdjMatrix 25} (pivot : Fin 25)
    (bad : CutObstruction 25 85 105 A) (degreePivot : degree A pivot = 11) : False := by
  apply pinnedCertificate_eliminates_at pivot (by decide) bad degreePivot covered
    (groups.flatMap fun g => g.graphRows 25 85 105 11)
  intro word hw
  rw [← score_eq]
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.1 hw)
  exact checked ⟨i, hi⟩

end Erdos23PinnedDegreeEleven

#print axioms Erdos23PinnedDegreeEleven.eliminates
