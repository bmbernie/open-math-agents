import Erdos23Certificate103R1H8CoreBridge
import Erdos23Certificate103R1H8CoreHost75
import Erdos23Certificate103R1H8CoreHost76
import Erdos23Certificate103R1H8CoreHost77
import Erdos23Certificate103R1H8CoreHost78
import Erdos23Certificate103R1H8CoreHost79
import Erdos23Certificate103R1H8CoreHost80
import Erdos23Certificate103R1H8CoreHost81
import Erdos23Certificate103R1H8CoreHost82
import Erdos23Certificate103R1H8CoreHost83
import Erdos23Certificate103R1H8CoreHost84
import Erdos23Certificate103R1H8CoreHost85
import Erdos23Certificate103R1H8CoreHost86
import Erdos23Certificate103R1H8CoreHost87
import Erdos23Certificate103R1H8CoreHost88
import Erdos23Certificate103R1H8CoreHost89

namespace Erdos23Certificate103R1H8
open Erdos23Enumeration
set_option maxHeartbeats 400000
set_option maxRecDepth 12000

theorem checked75 : score (matrix 8 0x4082113) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host75 = matrix 8 0x4082113 :=
    padded_eq 0x4082113 Erdos23Certificate103R1H8Core.padding75 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host75 = -19051828920115200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host75).trans Erdos23Certificate103R1H8Core.value75_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host75 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host75).trans Erdos23Certificate103R1H8Core.value75_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host75 = -88279644672000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host75).trans Erdos23Certificate103R1H8Core.value75_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host75 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host75).trans Erdos23Certificate103R1H8Core.value75_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host75 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host75).trans Erdos23Certificate103R1H8Core.value75_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host75 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host75).trans Erdos23Certificate103R1H8Core.value75_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host75 = -34332112224429745750329600 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host75).trans Erdos23Certificate103R1H8Core.value75_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host75 = -5993598900895956351014400 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host75).trans Erdos23Certificate103R1H8Core.value75_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host75 = 2289766648541992895865600 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host75).trans Erdos23Certificate103R1H8Core.value75_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host75 = -5648727337426304326425600 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host75).trans Erdos23Certificate103R1H8Core.value75_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host75 = -61594150801923260121600 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host75).trans Erdos23Certificate103R1H8Core.value75_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host75 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host75).trans Erdos23Certificate103R1H8Core.value75_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host75 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host75).trans Erdos23Certificate103R1H8Core.value75_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host75 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host75).trans Erdos23Certificate103R1H8Core.value75_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host75 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host75).trans Erdos23Certificate103R1H8Core.value75_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host75 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host75).trans Erdos23Certificate103R1H8Core.value75_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host75 = 1311535206422800017561600 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host75).trans Erdos23Certificate103R1H8Core.value75_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host75 = -35424664288493157089280 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host75).trans Erdos23Certificate103R1H8Core.value75_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host75 = -303855597963519687129600 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host75).trans Erdos23Certificate103R1H8Core.value75_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host75 = -154658849412820580931840 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host75).trans Erdos23Certificate103R1H8Core.value75_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host75 = -62068778435041170199614720 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host75).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked76 : score (matrix 8 0xc082113) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host76 = matrix 8 0xc082113 :=
    padded_eq 0xc082113 Erdos23Certificate103R1H8Core.padding76 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host76 = -15197354221363200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host76).trans Erdos23Certificate103R1H8Core.value76_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host76 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host76).trans Erdos23Certificate103R1H8Core.value76_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host76 = -319204217088000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host76).trans Erdos23Certificate103R1H8Core.value76_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host76 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host76).trans Erdos23Certificate103R1H8Core.value76_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host76 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host76).trans Erdos23Certificate103R1H8Core.value76_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host76 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host76).trans Erdos23Certificate103R1H8Core.value76_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host76 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host76).trans Erdos23Certificate103R1H8Core.value76_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host76 = 9947158400994284487628800 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host76).trans Erdos23Certificate103R1H8Core.value76_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host76 = -107611477790377599833241600 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host76).trans Erdos23Certificate103R1H8Core.value76_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host76 = -104893069015095781667788800 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host76).trans Erdos23Certificate103R1H8Core.value76_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host76 = 76380438355420888130457600 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host76).trans Erdos23Certificate103R1H8Core.value76_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host76 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host76).trans Erdos23Certificate103R1H8Core.value76_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host76 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host76).trans Erdos23Certificate103R1H8Core.value76_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host76 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host76).trans Erdos23Certificate103R1H8Core.value76_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host76 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host76).trans Erdos23Certificate103R1H8Core.value76_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host76 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host76).trans Erdos23Certificate103R1H8Core.value76_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host76 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host76).trans Erdos23Certificate103R1H8Core.value76_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host76 = 0 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host76).trans Erdos23Certificate103R1H8Core.value76_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host76 = -311208946952295315628800 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host76).trans Erdos23Certificate103R1H8Core.value76_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host76 = -402936956472325945021440 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host76).trans Erdos23Certificate103R1H8Core.value76_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host76 = -142407654390934030143594240 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host76).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked77 : score (matrix 8 0xc084033) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host77 = matrix 8 0xc084033 :=
    padded_eq 0xc084033 Erdos23Certificate103R1H8Core.padding77 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host77 = -10660798207180800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host77).trans Erdos23Certificate103R1H8Core.value77_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host77 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host77).trans Erdos23Certificate103R1H8Core.value77_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host77 = 1559187302400000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host77).trans Erdos23Certificate103R1H8Core.value77_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host77 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host77).trans Erdos23Certificate103R1H8Core.value77_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host77 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host77).trans Erdos23Certificate103R1H8Core.value77_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host77 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host77).trans Erdos23Certificate103R1H8Core.value77_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host77 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host77).trans Erdos23Certificate103R1H8Core.value77_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host77 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host77).trans Erdos23Certificate103R1H8Core.value77_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host77 = -97004616257976681850675200 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host77).trans Erdos23Certificate103R1H8Core.value77_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host77 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host77).trans Erdos23Certificate103R1H8Core.value77_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host77 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host77).trans Erdos23Certificate103R1H8Core.value77_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host77 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host77).trans Erdos23Certificate103R1H8Core.value77_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host77 = 40454642585777529071923200 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host77).trans Erdos23Certificate103R1H8Core.value77_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host77 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host77).trans Erdos23Certificate103R1H8Core.value77_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host77 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host77).trans Erdos23Certificate103R1H8Core.value77_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host77 = 2698583572627572621312000 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host77).trans Erdos23Certificate103R1H8Core.value77_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host77 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host77).trans Erdos23Certificate103R1H8Core.value77_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host77 = 0 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host77).trans Erdos23Certificate103R1H8Core.value77_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host77 = -4544222728188776777856000 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host77).trans Erdos23Certificate103R1H8Core.value77_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host77 = 0 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host77).trans Erdos23Certificate103R1H8Core.value77_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host77 = -67497223732541156935296000 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host77).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked78 : score (matrix 8 0x182113) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host78 = matrix 8 0x182113 :=
    padded_eq 0x182113 Erdos23Certificate103R1H8Core.padding78 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host78 = -13996164757478400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host78).trans Erdos23Certificate103R1H8Core.value78_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host78 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host78).trans Erdos23Certificate103R1H8Core.value78_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host78 = 2327820404448000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host78).trans Erdos23Certificate103R1H8Core.value78_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host78 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host78).trans Erdos23Certificate103R1H8Core.value78_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host78 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host78).trans Erdos23Certificate103R1H8Core.value78_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host78 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host78).trans Erdos23Certificate103R1H8Core.value78_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host78 = -32047583133151498846348800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host78).trans Erdos23Certificate103R1H8Core.value78_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host78 = 6433487879374577988288000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host78).trans Erdos23Certificate103R1H8Core.value78_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host78 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host78).trans Erdos23Certificate103R1H8Core.value78_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host78 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host78).trans Erdos23Certificate103R1H8Core.value78_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host78 = 1079530016092617179462400 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host78).trans Erdos23Certificate103R1H8Core.value78_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host78 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host78).trans Erdos23Certificate103R1H8Core.value78_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host78 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host78).trans Erdos23Certificate103R1H8Core.value78_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host78 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host78).trans Erdos23Certificate103R1H8Core.value78_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host78 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host78).trans Erdos23Certificate103R1H8Core.value78_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host78 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host78).trans Erdos23Certificate103R1H8Core.value78_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host78 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host78).trans Erdos23Certificate103R1H8Core.value78_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host78 = -131735470322833927925760 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host78).trans Erdos23Certificate103R1H8Core.value78_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host78 = 113125923744939494978400 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host78).trans Erdos23Certificate103R1H8Core.value78_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host78 = 73763068346975731416000 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host78).trans Erdos23Certificate103R1H8Core.value78_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host78 = -36147756068945622380129760 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host78).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked79 : score (matrix 8 0x382113) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host79 = matrix 8 0x382113 :=
    padded_eq 0x382113 Erdos23Certificate103R1H8Core.padding79 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host79 = -10460157433804800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host79).trans Erdos23Certificate103R1H8Core.value79_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host79 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host79).trans Erdos23Certificate103R1H8Core.value79_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host79 = 1709979543840000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host79).trans Erdos23Certificate103R1H8Core.value79_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host79 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host79).trans Erdos23Certificate103R1H8Core.value79_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host79 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host79).trans Erdos23Certificate103R1H8Core.value79_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host79 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host79).trans Erdos23Certificate103R1H8Core.value79_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host79 = -29754774628357672221811200 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host79).trans Erdos23Certificate103R1H8Core.value79_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host79 = -60456111959536434547200 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host79).trans Erdos23Certificate103R1H8Core.value79_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host79 = -30139083451787101118035200 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host79).trans Erdos23Certificate103R1H8Core.value79_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host79 = -21071206839067183805241600 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host79).trans Erdos23Certificate103R1H8Core.value79_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host79 = 3547625180108166435974400 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host79).trans Erdos23Certificate103R1H8Core.value79_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host79 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host79).trans Erdos23Certificate103R1H8Core.value79_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host79 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host79).trans Erdos23Certificate103R1H8Core.value79_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host79 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host79).trans Erdos23Certificate103R1H8Core.value79_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host79 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host79).trans Erdos23Certificate103R1H8Core.value79_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host79 = 1398525233986062665625600 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host79).trans Erdos23Certificate103R1H8Core.value79_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host79 = 5366259865278282407500800 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host79).trans Erdos23Certificate103R1H8Core.value79_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host79 = 163117014846674678496000 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host79).trans Erdos23Certificate103R1H8Core.value79_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host79 = 46781016191975025303840 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host79).trans Erdos23Certificate103R1H8Core.value79_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host79 = -914559646104609172242240 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host79).trans Erdos23Certificate103R1H8Core.value79_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host79 = -80167950256829741538976800 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host79).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked80 : score (matrix 8 0xd82113) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host80 = matrix 8 0xd82113 :=
    padded_eq 0xd82113 Erdos23Certificate103R1H8Core.padding80 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host80 = -6033456586828800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host80).trans Erdos23Certificate103R1H8Core.value80_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host80 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host80).trans Erdos23Certificate103R1H8Core.value80_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host80 = 1364288889600000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host80).trans Erdos23Certificate103R1H8Core.value80_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host80 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host80).trans Erdos23Certificate103R1H8Core.value80_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host80 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host80).trans Erdos23Certificate103R1H8Core.value80_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host80 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host80).trans Erdos23Certificate103R1H8Core.value80_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host80 = -9126028837648439226432000 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host80).trans Erdos23Certificate103R1H8Core.value80_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host80 = -360917943172225047878400 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host80).trans Erdos23Certificate103R1H8Core.value80_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host80 = -18914186371592032358947200 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host80).trans Erdos23Certificate103R1H8Core.value80_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host80 = -203234592117204277862400 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host80).trans Erdos23Certificate103R1H8Core.value80_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host80 = 12685514151031478909222400 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host80).trans Erdos23Certificate103R1H8Core.value80_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host80 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host80).trans Erdos23Certificate103R1H8Core.value80_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host80 = -2511826971947371529510400 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host80).trans Erdos23Certificate103R1H8Core.value80_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host80 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host80).trans Erdos23Certificate103R1H8Core.value80_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host80 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host80).trans Erdos23Certificate103R1H8Core.value80_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host80 = -6418351826734436635449600 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host80).trans Erdos23Certificate103R1H8Core.value80_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host80 = 5860507550758318209024000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host80).trans Erdos23Certificate103R1H8Core.value80_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host80 = 4591974450555323055360 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host80).trans Erdos23Certificate103R1H8Core.value80_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host80 = -49106254466538907792320 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host80).trans Erdos23Certificate103R1H8Core.value80_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host80 = -508199050705956144796800 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host80).trans Erdos23Certificate103R1H8Core.value80_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host80 = -24210405869372651687367360 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host80).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked81 : score (matrix 8 0x1982113) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host81 = matrix 8 0x1982113 :=
    padded_eq 0x1982113 Erdos23Certificate103R1H8Core.padding81 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host81 = -7010300739686400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host81).trans Erdos23Certificate103R1H8Core.value81_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host81 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host81).trans Erdos23Certificate103R1H8Core.value81_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host81 = 740322026496000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host81).trans Erdos23Certificate103R1H8Core.value81_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host81 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host81).trans Erdos23Certificate103R1H8Core.value81_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host81 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host81).trans Erdos23Certificate103R1H8Core.value81_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host81 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host81).trans Erdos23Certificate103R1H8Core.value81_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host81 = -17758253355117195938112000 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host81).trans Erdos23Certificate103R1H8Core.value81_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host81 = -5878276044673948530278400 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host81).trans Erdos23Certificate103R1H8Core.value81_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host81 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host81).trans Erdos23Certificate103R1H8Core.value81_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host81 = 845636345224983707558400 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host81).trans Erdos23Certificate103R1H8Core.value81_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host81 = 2517551078545825125811200 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host81).trans Erdos23Certificate103R1H8Core.value81_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host81 = 4950660147557856005687040 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host81).trans Erdos23Certificate103R1H8Core.value81_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host81 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host81).trans Erdos23Certificate103R1H8Core.value81_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host81 = 10622480942269562540716800 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host81).trans Erdos23Certificate103R1H8Core.value81_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host81 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host81).trans Erdos23Certificate103R1H8Core.value81_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host81 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host81).trans Erdos23Certificate103R1H8Core.value81_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host81 = 9015484111573432219660800 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host81).trans Erdos23Certificate103R1H8Core.value81_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host81 = 1274021939798340823437120 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host81).trans Erdos23Certificate103R1H8Core.value81_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host81 = 435399289525361715828480 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host81).trans Erdos23Certificate103R1H8Core.value81_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host81 = 187117209293547236064960 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host81).trans Erdos23Certificate103R1H8Core.value81_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host81 = -58157049192635093625600 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host81).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked82 : score (matrix 8 0x6113) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host82 = matrix 8 0x6113 :=
    padded_eq 0x6113 Erdos23Certificate103R1H8Core.padding82 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host82 = -19695732021504000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host82).trans Erdos23Certificate103R1H8Core.value82_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host82 = 831690768384000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host82).trans Erdos23Certificate103R1H8Core.value82_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host82 = -1004229199296000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host82).trans Erdos23Certificate103R1H8Core.value82_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host82 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host82).trans Erdos23Certificate103R1H8Core.value82_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host82 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host82).trans Erdos23Certificate103R1H8Core.value82_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host82 = -3711939538633092421632000 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host82).trans Erdos23Certificate103R1H8Core.value82_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host82 = 40722882664210838764070400 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host82).trans Erdos23Certificate103R1H8Core.value82_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host82 = -12887100953194029423436800 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host82).trans Erdos23Certificate103R1H8Core.value82_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host82 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host82).trans Erdos23Certificate103R1H8Core.value82_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host82 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host82).trans Erdos23Certificate103R1H8Core.value82_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host82 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host82).trans Erdos23Certificate103R1H8Core.value82_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host82 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host82).trans Erdos23Certificate103R1H8Core.value82_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host82 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host82).trans Erdos23Certificate103R1H8Core.value82_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host82 = 2762506435459055664844800 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host82).trans Erdos23Certificate103R1H8Core.value82_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host82 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host82).trans Erdos23Certificate103R1H8Core.value82_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host82 = -12451634752410448692624000 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host82).trans Erdos23Certificate103R1H8Core.value82_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host82 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host82).trans Erdos23Certificate103R1H8Core.value82_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host82 = 978087800723293202595840 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host82).trans Erdos23Certificate103R1H8Core.value82_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host82 = 1880883226459123578610560 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host82).trans Erdos23Certificate103R1H8Core.value82_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host82 = 2516561474307497314283520 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host82).trans Erdos23Certificate103R1H8Core.value82_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host82 = -58024095493762013287680 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host82).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked83 : score (matrix 8 0x8006113) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host83 = matrix 8 0x8006113 :=
    padded_eq 0x8006113 Erdos23Certificate103R1H8Core.padding83 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host83 = -19705634100172800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host83).trans Erdos23Certificate103R1H8Core.value83_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host83 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host83).trans Erdos23Certificate103R1H8Core.value83_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host83 = -2380770093888000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host83).trans Erdos23Certificate103R1H8Core.value83_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host83 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host83).trans Erdos23Certificate103R1H8Core.value83_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host83 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host83).trans Erdos23Certificate103R1H8Core.value83_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host83 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host83).trans Erdos23Certificate103R1H8Core.value83_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host83 = -18699788451859613296358400 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host83).trans Erdos23Certificate103R1H8Core.value83_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host83 = 2060453360891080323072000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host83).trans Erdos23Certificate103R1H8Core.value83_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host83 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host83).trans Erdos23Certificate103R1H8Core.value83_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host83 = -35530442816971367184883200 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host83).trans Erdos23Certificate103R1H8Core.value83_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host83 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host83).trans Erdos23Certificate103R1H8Core.value83_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host83 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host83).trans Erdos23Certificate103R1H8Core.value83_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host83 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host83).trans Erdos23Certificate103R1H8Core.value83_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host83 = 7493443850371055664844800 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host83).trans Erdos23Certificate103R1H8Core.value83_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host83 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host83).trans Erdos23Certificate103R1H8Core.value83_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host83 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host83).trans Erdos23Certificate103R1H8Core.value83_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host83 = 3934605619268400052684800 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host83).trans Erdos23Certificate103R1H8Core.value83_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host83 = 0 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host83).trans Erdos23Certificate103R1H8Core.value83_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host83 = 890587717057052812488960 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host83).trans Erdos23Certificate103R1H8Core.value83_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host83 = 220367366437713943852800 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host83).trans Erdos23Certificate103R1H8Core.value83_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host83 = -61717177548866477684298240 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host83).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked84 : score (matrix 8 0xe113) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host84 = matrix 8 0xe113 :=
    padded_eq 0xe113 Erdos23Certificate103R1H8Core.padding84 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host84 = -11692294594790400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host84).trans Erdos23Certificate103R1H8Core.value84_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host84 = 371840581632000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host84).trans Erdos23Certificate103R1H8Core.value84_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host84 = 540555416064000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host84).trans Erdos23Certificate103R1H8Core.value84_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host84 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host84).trans Erdos23Certificate103R1H8Core.value84_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host84 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host84).trans Erdos23Certificate103R1H8Core.value84_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host84 = -1126984166369463352819200 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host84).trans Erdos23Certificate103R1H8Core.value84_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host84 = -1699488460943422956288000 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host84).trans Erdos23Certificate103R1H8Core.value84_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host84 = 3052499565559334959468800 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host84).trans Erdos23Certificate103R1H8Core.value84_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host84 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host84).trans Erdos23Certificate103R1H8Core.value84_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host84 = 2518811386724879254022400 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host84).trans Erdos23Certificate103R1H8Core.value84_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host84 = 10703616197431492713024000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host84).trans Erdos23Certificate103R1H8Core.value84_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host84 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host84).trans Erdos23Certificate103R1H8Core.value84_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host84 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host84).trans Erdos23Certificate103R1H8Core.value84_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host84 = 1874642008256530333372800 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host84).trans Erdos23Certificate103R1H8Core.value84_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host84 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host84).trans Erdos23Certificate103R1H8Core.value84_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host84 = -10308191964960178400644800 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host84).trans Erdos23Certificate103R1H8Core.value84_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host84 = 1659270933629584250976000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host84).trans Erdos23Certificate103R1H8Core.value84_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host84 = 449281867515745003564800 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host84).trans Erdos23Certificate103R1H8Core.value84_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host84 = 1446413674378040182249920 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host84).trans Erdos23Certificate103R1H8Core.value84_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host84 = 2151810919290721230796800 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host84).trans Erdos23Certificate103R1H8Core.value84_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host84 = -58216636581136782276480 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host84).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked85 : score (matrix 8 0x20e113) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host85 = matrix 8 0x20e113 :=
    padded_eq 0x20e113 Erdos23Certificate103R1H8Core.padding85 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host85 = -3509522931225600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host85).trans Erdos23Certificate103R1H8Core.value85_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host85 = 327835779072000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host85).trans Erdos23Certificate103R1H8Core.value85_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host85 = 1661730420960000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host85).trans Erdos23Certificate103R1H8Core.value85_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host85 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host85).trans Erdos23Certificate103R1H8Core.value85_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host85 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host85).trans Erdos23Certificate103R1H8Core.value85_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host85 = -872157661701237032025600 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host85).trans Erdos23Certificate103R1H8Core.value85_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host85 = 4870396330913982144268800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host85).trans Erdos23Certificate103R1H8Core.value85_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host85 = 998772511840889880902400 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host85).trans Erdos23Certificate103R1H8Core.value85_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host85 = -13176860163636202315603200 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host85).trans Erdos23Certificate103R1H8Core.value85_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host85 = 2238939396284393932128000 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host85).trans Erdos23Certificate103R1H8Core.value85_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host85 = 8404052515343770278067200 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host85).trans Erdos23Certificate103R1H8Core.value85_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host85 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host85).trans Erdos23Certificate103R1H8Core.value85_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host85 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host85).trans Erdos23Certificate103R1H8Core.value85_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host85 = 8745577497570926645049600 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host85).trans Erdos23Certificate103R1H8Core.value85_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host85 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host85).trans Erdos23Certificate103R1H8Core.value85_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host85 = -13455546463843814766427200 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host85).trans Erdos23Certificate103R1H8Core.value85_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host85 = -959600752357097509516800 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host85).trans Erdos23Certificate103R1H8Core.value85_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host85 = -986828265975419212652160 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host85).trans Erdos23Certificate103R1H8Core.value85_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host85 = 1877619923937788433269760 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host85).trans Erdos23Certificate103R1H8Core.value85_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host85 = -313268486229631475191680 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host85).trans Erdos23Certificate103R1H8Core.value85_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host85 = -4148860349045250997730880 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host85).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked86 : score (matrix 8 0x40e113) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host86 = matrix 8 0x40e113 :=
    padded_eq 0x40e113 Erdos23Certificate103R1H8Core.padding86 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host86 = -6903446837529600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host86).trans Erdos23Certificate103R1H8Core.value86_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host86 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host86).trans Erdos23Certificate103R1H8Core.value86_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host86 = 530831982144000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host86).trans Erdos23Certificate103R1H8Core.value86_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host86 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host86).trans Erdos23Certificate103R1H8Core.value86_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host86 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host86).trans Erdos23Certificate103R1H8Core.value86_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host86 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host86).trans Erdos23Certificate103R1H8Core.value86_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host86 = -36532622612882371510828800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host86).trans Erdos23Certificate103R1H8Core.value86_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host86 = 4372083488436562720972800 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host86).trans Erdos23Certificate103R1H8Core.value86_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host86 = 5895594765773179277932800 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host86).trans Erdos23Certificate103R1H8Core.value86_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host86 = 11902099523548893434208000 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host86).trans Erdos23Certificate103R1H8Core.value86_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host86 = 24956830239609440825510400 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host86).trans Erdos23Certificate103R1H8Core.value86_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host86 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host86).trans Erdos23Certificate103R1H8Core.value86_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host86 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host86).trans Erdos23Certificate103R1H8Core.value86_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host86 = -5554230414628044858912000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host86).trans Erdos23Certificate103R1H8Core.value86_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host86 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host86).trans Erdos23Certificate103R1H8Core.value86_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host86 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host86).trans Erdos23Certificate103R1H8Core.value86_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host86 = 317252462721401866867200 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host86).trans Erdos23Certificate103R1H8Core.value86_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host86 = 919136555018220944163840 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host86).trans Erdos23Certificate103R1H8Core.value86_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host86 = 427431908075748684166080 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host86).trans Erdos23Certificate103R1H8Core.value86_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host86 = -389365470702481413594240 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host86).trans Erdos23Certificate103R1H8Core.value86_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host86 = -58404410415050029513920 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host86).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked87 : score (matrix 8 0x100e113) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host87 = matrix 8 0x100e113 :=
    padded_eq 0x100e113 Erdos23Certificate103R1H8Core.padding87 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host87 = -8346983796403200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host87).trans Erdos23Certificate103R1H8Core.value87_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host87 = 327835779072000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host87).trans Erdos23Certificate103R1H8Core.value87_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host87 = 1062657794400000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host87).trans Erdos23Certificate103R1H8Core.value87_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host87 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host87).trans Erdos23Certificate103R1H8Core.value87_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host87 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host87).trans Erdos23Certificate103R1H8Core.value87_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host87 = -637433850461020539571200 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host87).trans Erdos23Certificate103R1H8Core.value87_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host87 = 95201362643196297254400 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host87).trans Erdos23Certificate103R1H8Core.value87_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host87 = 1635319805359182254956800 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host87).trans Erdos23Certificate103R1H8Core.value87_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host87 = -4428841762117420407187200 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host87).trans Erdos23Certificate103R1H8Core.value87_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host87 = -4959236988688122395827200 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host87).trans Erdos23Certificate103R1H8Core.value87_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host87 = -1955262159275185899072000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host87).trans Erdos23Certificate103R1H8Core.value87_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host87 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host87).trans Erdos23Certificate103R1H8Core.value87_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host87 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host87).trans Erdos23Certificate103R1H8Core.value87_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host87 = 8378735889853562540716800 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host87).trans Erdos23Certificate103R1H8Core.value87_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host87 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host87).trans Erdos23Certificate103R1H8Core.value87_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host87 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host87).trans Erdos23Certificate103R1H8Core.value87_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host87 = 4793862496639731734476800 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host87).trans Erdos23Certificate103R1H8Core.value87_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host87 = 437309872757314524286080 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host87).trans Erdos23Certificate103R1H8Core.value87_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host87 = 1213630001718576403171680 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host87).trans Erdos23Certificate103R1H8Core.value87_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host87 = 2324867515443952930834560 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host87).trans Erdos23Certificate103R1H8Core.value87_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host87 = -58338039057432555960480 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host87).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked88 : score (matrix 8 0x400e113) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host88 = matrix 8 0x400e113 :=
    padded_eq 0x400e113 Erdos23Certificate103R1H8Core.padding88 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host88 = -5722960646246400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host88).trans Erdos23Certificate103R1H8Core.value88_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host88 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host88).trans Erdos23Certificate103R1H8Core.value88_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host88 = 2124368371008000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host88).trans Erdos23Certificate103R1H8Core.value88_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host88 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host88).trans Erdos23Certificate103R1H8Core.value88_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host88 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host88).trans Erdos23Certificate103R1H8Core.value88_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host88 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host88).trans Erdos23Certificate103R1H8Core.value88_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host88 = -992438105868575524108800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host88).trans Erdos23Certificate103R1H8Core.value88_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host88 = -9372970363563234730944000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host88).trans Erdos23Certificate103R1H8Core.value88_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host88 = -7678013563374179211072000 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host88).trans Erdos23Certificate103R1H8Core.value88_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host88 = 7444408779977758508044800 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host88).trans Erdos23Certificate103R1H8Core.value88_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host88 = 30554847844283218577356800 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host88).trans Erdos23Certificate103R1H8Core.value88_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host88 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host88).trans Erdos23Certificate103R1H8Core.value88_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host88 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host88).trans Erdos23Certificate103R1H8Core.value88_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host88 = -5187388806910680754579200 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host88).trans Erdos23Certificate103R1H8Core.value88_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host88 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host88).trans Erdos23Certificate103R1H8Core.value88_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host88 = -17576231145009819318432000 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host88).trans Erdos23Certificate103R1H8Core.value88_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host88 = 6053317796346812581593600 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host88).trans Erdos23Certificate103R1H8Core.value88_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host88 = 410367607378520605079040 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host88).trans Erdos23Certificate103R1H8Core.value88_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host88 = 484156693826206327025280 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host88).trans Erdos23Certificate103R1H8Core.value88_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host88 = -599844591785349832312320 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host88).trans Erdos23Certificate103R1H8Core.value88_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host88 = -58380129937722772348800 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host88).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked89 : score (matrix 8 0x800e113) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host89 = matrix 8 0x800e113 :=
    padded_eq 0x800e113 Erdos23Certificate103R1H8Core.padding89 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host89 = -10605531604723200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host89).trans Erdos23Certificate103R1H8Core.value89_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host89 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host89).trans Erdos23Certificate103R1H8Core.value89_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host89 = -90551969280000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host89).trans Erdos23Certificate103R1H8Core.value89_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host89 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host89).trans Erdos23Certificate103R1H8Core.value89_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host89 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host89).trans Erdos23Certificate103R1H8Core.value89_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host89 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host89).trans Erdos23Certificate103R1H8Core.value89_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host89 = -13700011181684536838764800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host89).trans Erdos23Certificate103R1H8Core.value89_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host89 = -8921765570144630350348800 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host89).trans Erdos23Certificate103R1H8Core.value89_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host89 = -2014483592961643893350400 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host89).trans Erdos23Certificate103R1H8Core.value89_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host89 = -1945324982718762170457600 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host89).trans Erdos23Certificate103R1H8Core.value89_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host89 = 16733834682737683358592000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host89).trans Erdos23Certificate103R1H8Core.value89_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host89 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host89).trans Erdos23Certificate103R1H8Core.value89_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host89 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host89).trans Erdos23Certificate103R1H8Core.value89_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host89 = 4118387060672530333372800 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host89).trans Erdos23Certificate103R1H8Core.value89_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host89 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host89).trans Erdos23Certificate103R1H8Core.value89_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host89 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host89).trans Erdos23Certificate103R1H8Core.value89_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host89 = -6985527928487096435750400 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host89).trans Erdos23Certificate103R1H8Core.value89_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host89 = 363153448184670113143680 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host89).trans Erdos23Certificate103R1H8Core.value89_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host89 = 667139306039666761158720 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host89).trans Erdos23Certificate103R1H8Core.value89_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host89 = -72095465936898426201600 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host89).trans Erdos23Certificate103R1H8Core.value89_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host89 = -22452777798302217548606400 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host89).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checkedWindow75 (i : Fin 15) :
    score (matrix 8 (FlagHosts8.masks8[75 + i.val]?.getD 0)) < 0 := by
  fin_cases i
  · exact checked75
  · exact checked76
  · exact checked77
  · exact checked78
  · exact checked79
  · exact checked80
  · exact checked81
  · exact checked82
  · exact checked83
  · exact checked84
  · exact checked85
  · exact checked86
  · exact checked87
  · exact checked88
  · exact checked89
end Erdos23Certificate103R1H8
