import Erdos23Certificate90H8CoreHost035PairOne10
import Erdos23Certificate90H8CorePlain2
import Erdos23Certificate90H8CoreHost035Tags
import Erdos23Certificate90H8CorePairData

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erd23Core

theorem number35_Pairs0 :
    (g0 host35 + (tg1 host35 tags35_4 + (tg3 host35 tags35_5 + (tg4 host35 tags35_5 + (tg5 host35 tags35_5 + 0))))) = 1023694824735884231884800000000000000 := by
  decide +kernel

theorem number35_Pairs1 :
    (tg2 host35 tags35_5 + 0) = -1903616261848834283520000000000000000 := by
  rw [← fastPlain2_eq host35 tags35_5 tagOK35_5]
  decide +kernel

theorem number35_Pairs2 :
    (tg7 host35 tags35_6 + 0) = 0 := by
  decide +kernel

theorem number35_Pairs3 :
    (tg8 host35 tags35_6 + (tg9 host35 tags35_6 + (tg10 host35 tags35_6 + (tg11 host35 tags35_6 + (tg12 host35 tags35_6 + (tg13 host35 tags35_6 + 0)))))) = 5564073883609640406712320000000000000 := by
  have q8 : tg8 host35 tags35_6 = 0 := by decide +kernel
  have q9 : tg9 host35 tags35_6 = 0 := by decide +kernel
  have q10 : tg10 host35 tags35_6 = 5564073883609640406712320000000000000 := pairOne35_10
  have q11 : tg11 host35 tags35_6 = 0 := by decide +kernel
  have q12 : tg12 host35 tags35_6 = 0 := by decide +kernel
  have q13 : tg13 host35 tags35_6 = 0 := by decide +kernel
  exact (congrArg₂ Int.add q8 (congrArg₂ Int.add q9 (congrArg₂ Int.add q10 (congrArg₂ Int.add q11 (congrArg₂ Int.add q12 (congrArg₂ Int.add q13 (rfl : (Int.ofNat 0) = 0))))))).trans (by decide +kernel)

theorem number35_Pairs4 :
    (tg14 host35 tags35_6 + (tg15 host35 tags35_6 + (tg16 host35 tags35_6 + (tg17 host35 tags35_6 + (tg18 host35 tags35_6 + (tg19 host35 tags35_6 + 0)))))) = 0 := by
  decide +kernel

theorem number35_Pairs5 :
    (tg20 host35 tags35_6 + (tg21 host35 tags35_6 + (tg22 host35 tags35_6 + (tg23 host35 tags35_6 + (tg24 host35 tags35_6 + (tg25 host35 tags35_6 + 0)))))) = 0 := by
  decide +kernel

theorem number35_Pairs6 :
    (tg26 host35 tags35_6 + (tg27 host35 tags35_6 + (tg28 host35 tags35_6 + (tg29 host35 tags35_6 + (tg30 host35 tags35_6 + (tg31 host35 tags35_6 + 0)))))) = 0 := by
  have q26 : tg26 host35 tags35_6 = 0 := by decide +kernel
  have q27 : tg27 host35 tags35_6 = 0 := by decide +kernel
  have q28 : tg28 host35 tags35_6 = 0 := by decide +kernel
  have q29 : tg29 host35 tags35_6 = 0 := by decide +kernel
  have q30 : tg30 host35 tags35_6 = 0 := by decide +kernel
  have q31 : tg31 host35 tags35_6 = 0 := by decide +kernel
  exact (congrArg₂ Int.add q26 (congrArg₂ Int.add q27 (congrArg₂ Int.add q28 (congrArg₂ Int.add q29 (congrArg₂ Int.add q30 (congrArg₂ Int.add q31 (rfl : (Int.ofNat 0) = 0))))))).trans (by decide +kernel)

theorem number35_Pairs7 :
    (tg32 host35 tags35_6 + (tg33 host35 tags35_6 + (tg34 host35 tags35_6 + (tg35 host35 tags35_6 + (tg36 host35 tags35_6 + (tg37 host35 tags35_6 + 0)))))) = 0 := by
  have q32 : tg32 host35 tags35_6 = 0 := by decide +kernel
  have q33 : tg33 host35 tags35_6 = 0 := by decide +kernel
  have q34 : tg34 host35 tags35_6 = 0 := by decide +kernel
  have q35 : tg35 host35 tags35_6 = 0 := by decide +kernel
  have q36 : tg36 host35 tags35_6 = 0 := by decide +kernel
  have q37 : tg37 host35 tags35_6 = 0 := by decide +kernel
  exact (congrArg₂ Int.add q32 (congrArg₂ Int.add q33 (congrArg₂ Int.add q34 (congrArg₂ Int.add q35 (congrArg₂ Int.add q36 (congrArg₂ Int.add q37 (rfl : (Int.ofNat 0) = 0))))))).trans (by decide +kernel)

theorem number35_Pairs8 :
    (tg39 host35 tags35_6 + (tg40 host35 tags35_6 + (tg42 host35 tags35_6 + (tg43 host35 tags35_6 + (tg52 host35 tags35_6 + 0))))) = 0 := by
  have q39 : tg39 host35 tags35_6 = 0 := by decide +kernel
  have q40 : tg40 host35 tags35_6 = 0 := by decide +kernel
  have q42 : tg42 host35 tags35_6 = 0 := by decide +kernel
  have q43 : tg43 host35 tags35_6 = 0 := by decide +kernel
  have q52 : tg52 host35 tags35_6 = 0 := by decide +kernel
  exact (congrArg₂ Int.add q39 (congrArg₂ Int.add q40 (congrArg₂ Int.add q42 (congrArg₂ Int.add q43 (congrArg₂ Int.add q52 (rfl : (Int.ofNat 0) = 0)))))).trans (by decide +kernel)

end Erdos23Certificate90H8Core
