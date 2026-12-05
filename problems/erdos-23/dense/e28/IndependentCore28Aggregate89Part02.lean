import IndependentCore28BaseReplay

namespace N5Reduction.Core28Histograms.Aggregate89

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedVariables false

def cert10 : SizeDual where
  sizes := fun h => 0
  incidences := fun t => match t with
    | (3, 5) => 52459
    | (3, 6) => 52459
    | (4, 2) => -97541
    | (4, 5) => 2459
    | (5, 3) => -97541
    | _ => 0
  pairCounts := fun h k => match h, k with
    | 4, 6 => -5020
    | 5, 6 => -4713
    | 6, 4 => 5020
    | 6, 5 => 4713
    | _, _ => 0
  pairMoments := fun h => 0
  cutWeights := fun h => 0
  rectangles := 0
  average := 0

def cert10Witness : BaseWitness (unpack 24 71468258951429) (unpack 5 137216) :=
  checkedSizeWitness _ _ cert10 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def cert11 : SizeDual where
  sizes := fun h => 0
  incidences := fun t => match t with
    | (3, 5) => 106557
    | (3, 6) => 106557
    | (4, 2) => -193443
    | (4, 5) => 6557
    | (5, 3) => -193443
    | _ => 0
  pairCounts := fun h k => match h, k with
    | 4, 6 => -10539
    | 5, 6 => -9602
    | 6, 4 => 10539
    | 6, 5 => 9602
    | _, _ => 0
  pairMoments := fun h => 0
  cutWeights := fun h => 0
  rectangles := 0
  average := 0

def cert11Witness : BaseWitness (unpack 24 71468258951429) (unpack 5 79616) :=
  checkedSizeWitness _ _ cert11 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def cert12 : SizeDual where
  sizes := fun h => 0
  incidences := fun t => match t with
    | (3, 5) => 26230
    | (3, 6) => 26230
    | (4, 2) => -73770
    | (4, 5) => 26230
    | (5, 3) => -73770
    | _ => 0
  pairCounts := fun h k => match h, k with
    | 5, 6 => 7104
    | 5, 7 => 2732
    | 6, 5 => -7104
    | 7, 5 => -2732
    | _, _ => 0
  pairMoments := fun h => 0
  cutWeights := fun h => 0
  rectangles := 0
  average := 0

def cert12Witness : BaseWitness (unpack 24 71468258951429) (unpack 5 25616) :=
  checkedSizeWitness _ _ cert12 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def cert13 : SizeDual where
  sizes := fun h => 0
  incidences := fun t => match t with
    | (3, 1) => -151148
    | (3, 5) => 176852
    | (3, 6) => 244852
    | (4, 5) => 116852
    | (5, 3) => -119148
    | (5, 4) => -31148
    | _ => 0
  pairCounts := fun h k => match h, k with
    | 4, 6 => 8426
    | 5, 4 => -24000
    | 5, 6 => -5967
    | 6, 4 => -72426
    | 6, 5 => -70033
    | 6, 6 => -48000
    | _, _ => 0
  pairMoments := fun h => match h with
    | 4 => 16000
    | 5 => 28000
    | 6 => 48000
    | _ => 0
  cutWeights := fun h => match h with
    | 4 => 32000
    | 5 => 36000
    | 6 => 40000
    | _ => 0
  rectangles := 64000
  average := 0

def cert13Witness : BaseWitness (unpack 24 36283906785299) (unpack 5 137216) :=
  checkedSizeWitness _ _ cert13 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def cert14 : SizeDual where
  sizes := fun h => 0
  incidences := fun t => match t with
    | (3, 1) => -40984
    | (3, 6) => 9016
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

def cert14Witness : BaseWitness (unpack 24 52776581201924) (unpack 5 202016) :=
  checkedSizeWitness _ _ cert14 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def group2 : List WitnessCase := [⟨unpack 24 71468258951429, unpack 5 137216, cert10Witness⟩, ⟨unpack 24 71468258951429, unpack 5 79616, cert11Witness⟩, ⟨unpack 24 71468258951429, unpack 5 25616, cert12Witness⟩, ⟨unpack 24 36283906785299, unpack 5 137216, cert13Witness⟩, ⟨unpack 24 52776581201924, unpack 5 202016, cert14Witness⟩]

end N5Reduction.Core28Histograms.Aggregate89
