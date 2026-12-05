import IndependentCore28BaseReplay

namespace N5Reduction.Core28Histograms.Aggregate89

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedVariables false

def cert15 : SizeDual where
  sizes := fun h => 0
  incidences := fun t => match t with
    | (3, 1) => -40984
    | (3, 6) => 9016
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

def cert15Witness : BaseWitness (unpack 24 52776581201924) (unpack 5 198416) :=
  checkedSizeWitness _ _ cert15 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def cert16 : SizeDual where
  sizes := fun h => 0
  incidences := fun t => match t with
    | (3, 1) => -40984
    | (3, 6) => 9016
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

def cert16Witness : BaseWitness (unpack 24 52776581201924) (unpack 5 140816) :=
  checkedSizeWitness _ _ cert16 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def cert17 : SizeDual where
  sizes := fun h => 0
  incidences := fun t => match t with
    | (3, 1) => -40984
    | (3, 6) => 9016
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

def cert17Witness : BaseWitness (unpack 24 52776581201924) (unpack 5 137216) :=
  checkedSizeWitness _ _ cert17 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def cert18 : SizeDual where
  sizes := fun h => 0
  incidences := fun t => match t with
    | (3, 1) => -40984
    | (3, 6) => 9016
    | (4, 5) => 9016
    | (5, 3) => -40984
    | _ => 0
  pairCounts := fun h k => match h, k with
    | 4, 6 => -2787
    | 5, 6 => -328
    | 5, 7 => -3279
    | 6, 4 => 2787
    | 6, 5 => 328
    | 7, 5 => 3279
    | _, _ => 0
  pairMoments := fun h => 0
  cutWeights := fun h => 0
  rectangles := 0
  average := 0

def cert18Witness : BaseWitness (unpack 24 52776581201924) (unpack 5 83216) :=
  checkedSizeWitness _ _ cert18 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def cert19 : SizeDual where
  sizes := fun h => 0
  incidences := fun t => match t with
    | (3, 1) => -40984
    | (3, 6) => 9016
    | (4, 5) => 9016
    | (5, 3) => -40984
    | _ => 0
  pairCounts := fun h k => match h, k with
    | 4, 6 => -1991
    | 5, 6 => -703
    | 6, 4 => 1991
    | 6, 5 => 703
    | _, _ => 0
  pairMoments := fun h => 0
  cutWeights := fun h => 0
  rectangles := 0
  average := 0

def cert19Witness : BaseWitness (unpack 24 52776581201924) (unpack 5 79616) :=
  checkedSizeWitness _ _ cert19 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def group3 : List WitnessCase := [⟨unpack 24 52776581201924, unpack 5 198416, cert15Witness⟩, ⟨unpack 24 52776581201924, unpack 5 140816, cert16Witness⟩, ⟨unpack 24 52776581201924, unpack 5 137216, cert17Witness⟩, ⟨unpack 24 52776581201924, unpack 5 83216, cert18Witness⟩, ⟨unpack 24 52776581201924, unpack 5 79616, cert19Witness⟩]

end N5Reduction.Core28Histograms.Aggregate89
