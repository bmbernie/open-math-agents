import IndependentCore28BaseReplay

namespace N5Reduction.Core28Histograms.Aggregate89

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedVariables false

def cert30 : SizeDual where
  sizes := fun h => 0
  incidences := fun t => match t with
    | (3, 6) => 9016
    | (4, 2) => -40984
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

def cert30Witness : BaseWitness (unpack 24 52776564425219) (unpack 5 79616) :=
  checkedSizeWitness _ _ cert30 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def cert31 : SizeDual where
  sizes := fun h => 0
  incidences := fun t => match t with
    | (3, 6) => 9016
    | (4, 2) => -40984
    | (4, 5) => 9016
    | (5, 3) => -40984
    | _ => 0
  pairCounts := fun h k => match h, k with
    | 5, 6 => -820
    | 6, 5 => 820
    | _, _ => 0
  pairMoments := fun h => 0
  cutWeights := fun h => 0
  rectangles := 0
  average := 0

def cert31Witness : BaseWitness (unpack 24 52776564425219) (unpack 5 22016) :=
  checkedSizeWitness _ _ cert31 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def cert32 : SizeDual where
  sizes := fun h => 0
  incidences := fun t => match t with
    | (3, 6) => 112962
    | (4, 2) => -70216
    | (4, 5) => 53148
    | (5, 4) => -6665
    | _ => 0
  pairCounts := fun h k => match h, k with
    | 4, 6 => 3677
    | 5, 4 => -11215
    | 5, 5 => 23364
    | 5, 6 => -2880
    | 6, 4 => -33584
    | 6, 5 => -32634
    | 6, 6 => -22430
    | _, _ => 0
  pairMoments := fun h => match h with
    | 4 => 7477
    | 5 => 13084
    | 6 => 22430
    | _ => 0
  cutWeights := fun h => match h with
    | 4 => 14953
    | 5 => 12150
    | 6 => 18692
    | _ => 0
  rectangles := 29907
  average := 0

def cert32Witness : BaseWitness (unpack 24 35184379429664) (unpack 5 137216) :=
  checkedSizeWitness _ _ cert32 5 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def cert33 : SizeDual where
  sizes := fun h => 0
  incidences := fun t => match t with
    | (3, 6) => 80634
    | (4, 2) => -50033
    | (4, 4) => 8634
    | (4, 5) => 37967
    | (5, 3) => -34033
    | _ => 0
  pairCounts := fun h k => match h, k with
    | 4, 6 => 2650
    | 5, 4 => -8000
    | 5, 6 => -2437
    | 6, 4 => -23984
    | 6, 5 => -22896
    | 6, 6 => -16000
    | _, _ => 0
  pairMoments := fun h => match h with
    | 4 => 5333
    | 5 => 9333
    | 6 => 16000
    | _ => 0
  cutWeights := fun h => match h with
    | 4 => 10667
    | 5 => 12000
    | 6 => 13333
    | _ => 0
  rectangles := 21333
  average := 0

def cert33Witness : BaseWitness (unpack 24 35184379494914) (unpack 5 137216) :=
  checkedSizeWitness _ _ cert33 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def group6 : List WitnessCase := [⟨unpack 24 52776564425219, unpack 5 79616, cert30Witness⟩, ⟨unpack 24 52776564425219, unpack 5 22016, cert31Witness⟩, ⟨unpack 24 35184379429664, unpack 5 137216, cert32Witness⟩, ⟨unpack 24 35184379494914, unpack 5 137216, cert33Witness⟩]

end N5Reduction.Core28Histograms.Aggregate89
