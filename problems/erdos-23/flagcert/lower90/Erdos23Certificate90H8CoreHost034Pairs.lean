import Erdos23Certificate90H8CorePlain2
import Erdos23Certificate90H8CoreHost034Tags
import Erdos23Certificate90H8CorePairData

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erd23Core

theorem number34_Pairs0 :
    (g0 host34 + (tg1 host34 tags34_4 + (tg3 host34 tags34_5 + (tg4 host34 tags34_5 + (tg5 host34 tags34_5 + 0))))) = 1754905413832944397516800000000000000 := by
  decide +kernel

theorem number34_Pairs1 :
    (tg2 host34 tags34_5 + 0) = -1282027278387990435840000000000000000 := by
  rw [← fastPlain2_eq host34 tags34_5 tagOK34_5]
  decide +kernel

theorem number34_Pairs2 :
    (tg7 host34 tags34_6 + 0) = 0 := by
  decide +kernel

theorem number34_Pairs3 :
    (tg8 host34 tags34_6 + (tg9 host34 tags34_6 + (tg10 host34 tags34_6 + (tg11 host34 tags34_6 + (tg12 host34 tags34_6 + (tg13 host34 tags34_6 + 0)))))) = -2435918818572306513008640000000000000 := by
  have q8 : tg8 host34 tags34_6 = 0 := by decide +kernel
  have q9 : tg9 host34 tags34_6 = -4254479763215284221696000000000000000 := by decide +kernel
  have q10 : tg10 host34 tags34_6 = 1818560944642977708687360000000000000 := by decide +kernel
  have q11 : tg11 host34 tags34_6 = 0 := by decide +kernel
  have q12 : tg12 host34 tags34_6 = 0 := by decide +kernel
  have q13 : tg13 host34 tags34_6 = 0 := by decide +kernel
  exact (congrArg₂ Int.add q8 (congrArg₂ Int.add q9 (congrArg₂ Int.add q10 (congrArg₂ Int.add q11 (congrArg₂ Int.add q12 (congrArg₂ Int.add q13 (rfl : (Int.ofNat 0) = 0))))))).trans (by decide +kernel)

theorem number34_Pairs4 :
    (tg14 host34 tags34_6 + (tg15 host34 tags34_6 + (tg16 host34 tags34_6 + (tg17 host34 tags34_6 + (tg18 host34 tags34_6 + (tg19 host34 tags34_6 + 0)))))) = 0 := by
  decide +kernel

theorem number34_Pairs5 :
    (tg20 host34 tags34_6 + (tg21 host34 tags34_6 + (tg22 host34 tags34_6 + (tg23 host34 tags34_6 + (tg24 host34 tags34_6 + (tg25 host34 tags34_6 + 0)))))) = 0 := by
  decide +kernel

theorem number34_Pairs6 :
    (tg26 host34 tags34_6 + (tg27 host34 tags34_6 + (tg28 host34 tags34_6 + (tg29 host34 tags34_6 + (tg30 host34 tags34_6 + (tg31 host34 tags34_6 + 0)))))) = 0 := by
  decide +kernel

theorem number34_Pairs7 :
    (tg32 host34 tags34_6 + (tg33 host34 tags34_6 + (tg34 host34 tags34_6 + (tg35 host34 tags34_6 + (tg36 host34 tags34_6 + (tg37 host34 tags34_6 + 0)))))) = 0 := by
  decide +kernel

theorem number34_Pairs8 :
    (tg39 host34 tags34_6 + (tg40 host34 tags34_6 + (tg42 host34 tags34_6 + (tg43 host34 tags34_6 + (tg52 host34 tags34_6 + 0))))) = 0 := by
  decide +kernel

end Erdos23Certificate90H8Core
