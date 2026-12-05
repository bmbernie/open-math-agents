import IndependentCore28BaseReplay

namespace N5Reduction.Core28Histograms.Aggregate89

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedVariables false

def cert5 : SizeDual where
  sizes := fun h => 0
  incidences := fun t => match t with
    | (3, 5) => 52459
    | (3, 6) => 52459
    | (4, 2) => -97541
    | (4, 5) => 2459
    | (5, 3) => -97541
    | _ => 0
  pairCounts := fun h k => match h, k with
    | 4, 6 => -6694
    | 5, 6 => -6284
    | 6, 4 => 6694
    | 6, 5 => 6284
    | 6, 8 => -11612
    | 8, 6 => 11612
    | _, _ => 0
  pairMoments := fun h => 0
  cutWeights := fun h => 0
  rectangles := 0
  average := 0

def cert5Witness : BaseWitness (unpack 24 71468258951429) (unpack 5 202241) :=
  checkedSizeWitness _ _ cert5 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def cert6 : SizeDual where
  sizes := fun h => 0
  incidences := fun t => match t with
    | (3, 5) => 106557
    | (3, 6) => 106557
    | (4, 2) => -193443
    | (4, 5) => 6557
    | (5, 3) => -193443
    | _ => 0
  pairCounts := fun h k => match h, k with
    | 4, 6 => -14754
    | 5, 6 => -13443
    | 6, 4 => 14754
    | 6, 5 => 13443
    | 6, 7 => -9180
    | 7, 6 => 9180
    | _, _ => 0
  pairMoments := fun h => 0
  cutWeights := fun h => 0
  rectangles := 0
  average := 0

def cert6Witness : BaseWitness (unpack 24 71468258951429) (unpack 5 202016) :=
  checkedSizeWitness _ _ cert6 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def cert7 : SizeDual where
  sizes := fun h => 0
  incidences := fun t => match t with
    | (3, 5) => 52459
    | (3, 6) => 52459
    | (4, 2) => -97541
    | (4, 5) => 2459
    | (5, 3) => -97541
    | _ => 0
  pairCounts := fun h k => match h, k with
    | 4, 6 => -5738
    | 6, 4 => 5738
    | 6, 7 => -2459
    | 7, 6 => 2459
    | _, _ => 0
  pairMoments := fun h => 0
  cutWeights := fun h => 0
  rectangles := 0
  average := 0

def cert7Witness : BaseWitness (unpack 24 71468258951429) (unpack 5 198416) :=
  checkedSizeWitness _ _ cert7 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def cert8 : SizeDual where
  sizes := fun h => 0
  incidences := fun t => match t with
    | (3, 5) => 169115
    | (3, 6) => 235115
    | (4, 2) => -160885
    | (4, 5) => 109115
    | (5, 3) => -130885
    | _ => 0
  pairCounts := fun h k => match h, k with
    | 4, 4 => -30000
    | 4, 5 => -2787
    | 4, 6 => -1295
    | 4, 7 => -60000
    | 5, 4 => -57213
    | 5, 5 => -30000
    | 6, 4 => -68705
    | 6, 5 => -70000
    | 6, 6 => -30000
    | 6, 7 => -1951
    | 7, 5 => -60000
    | 7, 6 => -28049
    | _, _ => 0
  pairMoments := fun h => match h with
    | 4 => 30000
    | 5 => 30000
    | 6 => 40000
    | 7 => 30000
    | _ => 0
  cutWeights := fun h => match h with
    | 4 => 22500
    | 5 => 36000
    | 6 => 40000
    | 7 => 60000
    | _ => 0
  rectangles := 60000
  average := 0

def cert8Witness : BaseWitness (unpack 24 71468258951429) (unpack 5 144416) :=
  checkedSizeWitness _ _ cert8 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def cert9 : SizeDual where
  sizes := fun h => 0
  incidences := fun t => match t with
    | (3, 5) => 106557
    | (3, 6) => 106557
    | (4, 2) => -193443
    | (4, 5) => 6557
    | (5, 3) => -193443
    | _ => 0
  pairCounts := fun h k => match h, k with
    | 4, 6 => -12295
    | 5, 6 => -11202
    | 6, 4 => 12295
    | 6, 5 => 11202
    | 6, 7 => -7650
    | 7, 6 => 7650
    | _, _ => 0
  pairMoments := fun h => 0
  cutWeights := fun h => 0
  rectangles := 0
  average := 0

def cert9Witness : BaseWitness (unpack 24 71468258951429) (unpack 5 140816) :=
  checkedSizeWitness _ _ cert9 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def group1 : List WitnessCase := [⟨unpack 24 71468258951429, unpack 5 202241, cert5Witness⟩, ⟨unpack 24 71468258951429, unpack 5 202016, cert6Witness⟩, ⟨unpack 24 71468258951429, unpack 5 198416, cert7Witness⟩, ⟨unpack 24 71468258951429, unpack 5 144416, cert8Witness⟩, ⟨unpack 24 71468258951429, unpack 5 140816, cert9Witness⟩]

end N5Reduction.Core28Histograms.Aggregate89
