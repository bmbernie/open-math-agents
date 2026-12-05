import IndependentCore28BaseReplay

namespace N5Reduction.Core28Histograms.Aggregate89

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedVariables false

def cert0 : SizeDual where
  sizes := fun h => 0
  incidences := fun t => match t with
    | (3, 5) => 100904
    | (3, 6) => 110743
    | (4, 2) => -168459
    | (4, 5) => 16782
    | (5, 3) => -166670
    | (5, 4) => -77180
    | _ => 0
  pairCounts := fun h k => match h, k with
    | 4, 6 => -7156
    | 4, 7 => -7156
    | 6, 6 => -5367
    | 6, 7 => -4865
    | 7, 6 => -5869
    | 7, 7 => 10958
    | _, _ => 0
  pairMoments := fun h => match h with
    | 4 => 1789
    | 6 => 5367
    | 7 => 5367
    | _ => 0
  cutWeights := fun h => match h with
    | 4 => 3578
    | 6 => 4473
    | 7 => 3802
    | _ => 0
  rectangles := 7156
  average := 0

def cert0Witness : BaseWitness (unpack 24 54975584534804) (unpack 5 198416) :=
  checkedSizeWitness _ _ cert0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def cert1 : SizeDual where
  sizes := fun h => 0
  incidences := fun t => match t with
    | (3, 5) => 104918
    | (3, 6) => 104918
    | (4, 2) => -195082
    | (4, 5) => 4918
    | (5, 3) => -195082
    | (5, 4) => -95082
    | _ => 0
  pairCounts := fun h k => match h, k with
    | 4, 6 => -10041
    | 5, 6 => -9426
    | 6, 4 => 10041
    | 6, 5 => 9426
    | _, _ => 0
  pairMoments := fun h => 0
  cutWeights := fun h => 0
  rectangles := 0
  average := 0

def cert1Witness : BaseWitness (unpack 24 54975584534804) (unpack 5 137216) :=
  checkedSizeWitness _ _ cert1 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def cert2 : SizeDual where
  sizes := fun h => 0
  incidences := fun t => match t with
    | (3, 5) => 380820
    | (3, 6) => 600820
    | (4, 2) => -335180
    | (4, 5) => 278820
    | (5, 3) => -265180
    | (5, 4) => -43180
    | _ => 0
  pairCounts := fun h k => match h, k with
    | 5, 4 => -72812
    | 5, 5 => -60000
    | 5, 6 => -16441
    | 6, 4 => -166406
    | 6, 5 => -173559
    | 6, 6 => -120000
    | _, _ => 0
  pairMoments := fun h => match h with
    | 4 => 46406
    | 5 => 70000
    | 6 => 120000
    | _ => 0
  cutWeights := fun h => match h with
    | 4 => 73594
    | 5 => 102000
    | 6 => 100000
    | _ => 0
  rectangles := 160000
  average := 0

def cert2Witness : BaseWitness (unpack 24 54975584534804) (unpack 5 79616) :=
  checkedSizeWitness _ _ cert2 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def cert3 : SizeDual where
  sizes := fun h => 0
  incidences := fun t => match t with
    | (3, 5) => 124942
    | (3, 6) => 198768
    | (4, 2) => -115326
    | (4, 5) => 90714
    | (5, 3) => -91836
    | (5, 4) => -17340
    | _ => 0
  pairCounts := fun h k => match h, k with
    | 5, 5 => -20134
    | 5, 6 => -6172
    | 6, 5 => -57586
    | 6, 6 => -40268
    | _, _ => 0
  pairMoments := fun h => match h with
    | 5 => 23490
    | 6 => 40268
    | _ => 0
  cutWeights := fun h => match h with
    | 5 => 34228
    | 6 => 33557
    | _ => 0
  rectangles := 53691
  average := 0

def cert3Witness : BaseWitness (unpack 24 54975584534804) (unpack 5 22016) :=
  checkedSizeWitness _ _ cert3 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def cert4 : SizeDual where
  sizes := fun h => 0
  incidences := fun t => match t with
    | (3, 5) => 106557
    | (3, 6) => 106557
    | (4, 2) => -193443
    | (4, 5) => 6557
    | (5, 3) => -193443
    | _ => 0
  pairCounts := fun h k => match h, k with
    | 4, 6 => -9836
    | 4, 7 => -11475
    | 6, 4 => 9836
    | 7, 4 => 11475
    | _, _ => 0
  pairMoments := fun h => 0
  cutWeights := fun h => 0
  rectangles := 0
  average := 0

def cert4Witness : BaseWitness (unpack 24 71468258951429) (unpack 5 263216) :=
  checkedSizeWitness _ _ cert4 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def group0 : List WitnessCase := [⟨unpack 24 54975584534804, unpack 5 198416, cert0Witness⟩, ⟨unpack 24 54975584534804, unpack 5 137216, cert1Witness⟩, ⟨unpack 24 54975584534804, unpack 5 79616, cert2Witness⟩, ⟨unpack 24 54975584534804, unpack 5 22016, cert3Witness⟩, ⟨unpack 24 71468258951429, unpack 5 263216, cert4Witness⟩]

end N5Reduction.Core28Histograms.Aggregate89
