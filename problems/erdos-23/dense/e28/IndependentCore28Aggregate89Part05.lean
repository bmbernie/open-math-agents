import IndependentCore28BaseReplay

namespace N5Reduction.Core28Histograms.Aggregate89

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedVariables false

def cert25 : SizeDual where
  sizes := fun h => 0
  incidences := fun t => match t with
    | (3, 5) => 101530
    | (3, 6) => 137086
    | (4, 2) => -94026
    | (4, 5) => 65974
    | (5, 3) => -67359
    | (5, 4) => -18470
    | _ => 0
  pairCounts := fun h k => match h, k with
    | 4, 6 => 2987
    | 5, 4 => -13333
    | 5, 6 => -4044
    | 6, 4 => -38543
    | 6, 5 => -38179
    | 6, 6 => -26667
    | _, _ => 0
  pairMoments := fun h => match h with
    | 4 => 8889
    | 5 => 15556
    | 6 => 26667
    | _ => 0
  cutWeights := fun h => match h with
    | 4 => 17778
    | 5 => 20000
    | 6 => 22222
    | _ => 0
  rectangles := 35556
  average := 0

def cert25Witness : BaseWitness (unpack 24 36283890008594) (unpack 5 137216) :=
  checkedSizeWitness _ _ cert25 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def cert26 : SizeDual where
  sizes := fun h => 0
  incidences := fun t => match t with
    | (3, 6) => 9016
    | (4, 2) => -40984
    | (4, 5) => 9016
    | (5, 3) => -40984
    | _ => 0
  pairCounts := fun h k => match h, k with
    | 4, 6 => -2787
    | 5, 6 => -984
    | 6, 4 => 2787
    | 6, 5 => 984
    | 6, 7 => -2623
    | 7, 6 => 2623
    | _, _ => 0
  pairMoments := fun h => 0
  cutWeights := fun h => 0
  rectangles := 0
  average := 0

def cert26Witness : BaseWitness (unpack 24 52776564425219) (unpack 5 202016) :=
  checkedSizeWitness _ _ cert26 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def cert27 : SizeDual where
  sizes := fun h => 0
  incidences := fun t => match t with
    | (3, 6) => 9016
    | (4, 2) => -40984
    | (4, 5) => 9016
    | (5, 3) => -40984
    | _ => 0
  pairCounts := fun h k => match h, k with
    | 4, 6 => -1991
    | 6, 4 => 1991
    | 6, 7 => -1874
    | 7, 6 => 1874
    | _, _ => 0
  pairMoments := fun h => 0
  cutWeights := fun h => 0
  rectangles := 0
  average := 0

def cert27Witness : BaseWitness (unpack 24 52776564425219) (unpack 5 198416) :=
  checkedSizeWitness _ _ cert27 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def cert28 : SizeDual where
  sizes := fun h => 0
  incidences := fun t => match t with
    | (3, 6) => 9016
    | (4, 2) => -40984
    | (4, 5) => 9016
    | (5, 3) => -40984
    | _ => 0
  pairCounts := fun h k => match h, k with
    | 4, 6 => -2322
    | 5, 6 => -820
    | 6, 4 => 2322
    | 6, 5 => 820
    | 6, 7 => -2186
    | 7, 6 => 2186
    | _, _ => 0
  pairMoments := fun h => 0
  cutWeights := fun h => 0
  rectangles := 0
  average := 0

def cert28Witness : BaseWitness (unpack 24 52776564425219) (unpack 5 140816) :=
  checkedSizeWitness _ _ cert28 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def cert29 : SizeDual where
  sizes := fun h => 0
  incidences := fun t => match t with
    | (3, 6) => 9016
    | (4, 2) => -40984
    | (4, 5) => 9016
    | (5, 3) => -40984
    | _ => 0
  pairCounts := fun h k => match h, k with
    | 4, 6 => -1742
    | 5, 6 => -615
    | 6, 4 => 1742
    | 6, 5 => 615
    | _, _ => 0
  pairMoments := fun h => 0
  cutWeights := fun h => 0
  rectangles := 0
  average := 0

def cert29Witness : BaseWitness (unpack 24 52776564425219) (unpack 5 137216) :=
  checkedSizeWitness _ _ cert29 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def group5 : List WitnessCase := [⟨unpack 24 36283890008594, unpack 5 137216, cert25Witness⟩, ⟨unpack 24 52776564425219, unpack 5 202016, cert26Witness⟩, ⟨unpack 24 52776564425219, unpack 5 198416, cert27Witness⟩, ⟨unpack 24 52776564425219, unpack 5 140816, cert28Witness⟩, ⟨unpack 24 52776564425219, unpack 5 137216, cert29Witness⟩]

end N5Reduction.Core28Histograms.Aggregate89
