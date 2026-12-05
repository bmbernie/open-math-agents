import IndependentCore28BaseReplay

namespace N5Reduction.Core28Histograms.Aggregate89

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedVariables false

def cert20 : SizeDual where
  sizes := fun h => 0
  incidences := fun t => match t with
    | (3, 1) => -40984
    | (3, 6) => 9016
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

def cert20Witness : BaseWitness (unpack 24 52776581201924) (unpack 5 22016) :=
  checkedSizeWitness _ _ cert20 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def cert21 : SizeDual where
  sizes := fun h => 0
  incidences := fun t => match t with
    | (3, 5) => 66478
    | (3, 6) => 104409
    | (4, 2) => -50763
    | (4, 5) => 49237
    | (5, 3) => -43867
    | _ => 0
  pairCounts := fun h k => match h, k with
    | 4, 6 => 3067
    | 5, 4 => -10345
    | 5, 6 => -3279
    | 6, 4 => -30653
    | 6, 5 => -29480
    | 6, 6 => -20690
    | _, _ => 0
  pairMoments := fun h => match h with
    | 4 => 6897
    | 5 => 12069
    | 6 => 20690
    | _ => 0
  cutWeights := fun h => match h with
    | 4 => 13793
    | 5 => 15517
    | 6 => 17241
    | _ => 0
  rectangles := 27586
  average := 0

def cert21Witness : BaseWitness (unpack 24 37383400587524) (unpack 5 137216) :=
  checkedSizeWitness _ _ cert21 9 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def cert22 : SizeDual where
  sizes := fun h => 0
  incidences := fun t => match t with
    | (3, 1) => -186695
    | (3, 6) => 280747
    | (4, 2) => -168090
    | (4, 5) => 131910
    | (5, 3) => -119253
    | (5, 4) => -16927
    | _ => 0
  pairCounts := fun h k => match h, k with
    | 4, 6 => 9850
    | 5, 4 => -27907
    | 5, 5 => 58140
    | 5, 6 => -6510
    | 6, 4 => -84269
    | 6, 5 => -81862
    | 6, 6 => -55814
    | _, _ => 0
  pairMoments := fun h => match h with
    | 4 => 18605
    | 5 => 32558
    | 6 => 55814
    | _ => 0
  cutWeights := fun h => match h with
    | 4 => 37209
    | 5 => 30233
    | 6 => 46512
    | _ => 0
  rectangles := 74419
  average := 0

def cert22Witness : BaseWitness (unpack 24 35184396206369) (unpack 5 137216) :=
  checkedSizeWitness _ _ cert22 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def cert23 : SizeDual where
  sizes := fun h => 0
  incidences := fun t => match t with
    | (3, 1) => -108416
    | (3, 6) => 158964
    | (4, 2) => -89699
    | (4, 5) => 73402
    | (5, 3) => -70983
    | (5, 4) => -12159
    | _ => 0
  pairCounts := fun h k => match h, k with
    | 4, 4 => 42781
    | 4, 6 => 6803
    | 5, 4 => -16043
    | 5, 5 => -16043
    | 5, 6 => -3796
    | 6, 4 => -49584
    | 6, 5 => -47006
    | 6, 6 => -32086
    | _, _ => 0
  pairMoments := fun h => match h with
    | 4 => 10695
    | 5 => 18717
    | 6 => 32086
    | _ => 0
  cutWeights := fun h => match h with
    | 4 => 10695
    | 5 => 27273
    | 6 => 26738
    | _ => 0
  rectangles := 42781
  average := 0

def cert23Witness : BaseWitness (unpack 24 35184396206369) (unpack 5 79616) :=
  checkedSizeWitness _ _ cert23 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def cert24 : SizeDual where
  sizes := fun h => 0
  incidences := fun t => match t with
    | (3, 1) => -71940
    | (3, 6) => 104444
    | (4, 5) => 44638
    | (5, 3) => -59806
    | _ => 0
  pairCounts := fun h k => match h, k with
    | 4, 6 => 3847
    | 5, 4 => -9101
    | 5, 5 => 18960
    | 5, 6 => -1854
    | 6, 4 => -28115
    | 6, 5 => -26964
    | 6, 6 => -18201
    | _, _ => 0
  pairMoments := fun h => match h with
    | 4 => 6067
    | 5 => 10617
    | 6 => 18201
    | _ => 0
  cutWeights := fun h => match h with
    | 4 => 12134
    | 5 => 9859
    | 6 => 15168
    | _ => 0
  rectangles := 24268
  average := 0

def cert24Witness : BaseWitness (unpack 24 35184396271619) (unpack 5 137216) :=
  checkedSizeWitness _ _ cert24 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def group4 : List WitnessCase := [⟨unpack 24 52776581201924, unpack 5 22016, cert20Witness⟩, ⟨unpack 24 37383400587524, unpack 5 137216, cert21Witness⟩, ⟨unpack 24 35184396206369, unpack 5 137216, cert22Witness⟩, ⟨unpack 24 35184396206369, unpack 5 79616, cert23Witness⟩, ⟨unpack 24 35184396271619, unpack 5 137216, cert24Witness⟩]

end N5Reduction.Core28Histograms.Aggregate89
