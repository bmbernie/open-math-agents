import Erdos23Certificate103R1H8CoreBridge
import Erdos23Certificate103R1H8CoreHost405
import Erdos23Certificate103R1H8CoreHost406
import Erdos23Certificate103R1H8CoreHost407
import Erdos23Certificate103R1H8CoreHost408
import Erdos23Certificate103R1H8CoreHost409

namespace Erdos23Certificate103R1H8
open Erdos23Enumeration
set_option maxHeartbeats 400000
set_option maxRecDepth 12000

theorem checked405 : score (matrix 8 0xcce5b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host405 = matrix 8 0xcce5b3 :=
    padded_eq 0xcce5b3 Erdos23Certificate103R1H8Core.padding405 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host405 = -25482473625600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host405).trans Erdos23Certificate103R1H8Core.value405_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host405 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host405).trans Erdos23Certificate103R1H8Core.value405_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host405 = 1439971875360000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host405).trans Erdos23Certificate103R1H8Core.value405_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host405 = -15822823838658276517627680 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host405).trans Erdos23Certificate103R1H8Core.value405_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host405 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host405).trans Erdos23Certificate103R1H8Core.value405_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host405 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host405).trans Erdos23Certificate103R1H8Core.value405_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host405 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host405).trans Erdos23Certificate103R1H8Core.value405_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host405 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host405).trans Erdos23Certificate103R1H8Core.value405_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host405 = 3557724904542609850060800 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host405).trans Erdos23Certificate103R1H8Core.value405_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host405 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host405).trans Erdos23Certificate103R1H8Core.value405_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host405 = 3657382508628177911827200 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host405).trans Erdos23Certificate103R1H8Core.value405_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host405 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host405).trans Erdos23Certificate103R1H8Core.value405_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host405 = -5170472640007292993990400 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host405).trans Erdos23Certificate103R1H8Core.value405_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host405 = 1508612796576000000000000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host405).trans Erdos23Certificate103R1H8Core.value405_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host405 = 12988126927484336804486400 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host405).trans Erdos23Certificate103R1H8Core.value405_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host405 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host405).trans Erdos23Certificate103R1H8Core.value405_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host405 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host405).trans Erdos23Certificate103R1H8Core.value405_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host405 = -5429314873604258230970880 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host405).trans Erdos23Certificate103R1H8Core.value405_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host405 = 3420071884869041007820800 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host405).trans Erdos23Certificate103R1H8Core.value405_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host405 = -182105411273305539816960 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host405).trans Erdos23Certificate103R1H8Core.value405_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host405 = -58308339708567708210720 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host405).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked406 : score (matrix 8 0x12ce5b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host406 = matrix 8 0x12ce5b3 :=
    padded_eq 0x12ce5b3 Erdos23Certificate103R1H8Core.padding406 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host406 = -7127970890342400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host406).trans Erdos23Certificate103R1H8Core.value406_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host406 = 63806963712000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host406).trans Erdos23Certificate103R1H8Core.value406_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host406 = -6926710072608000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host406).trans Erdos23Certificate103R1H8Core.value406_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host406 = -15095638712243996017334400 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host406).trans Erdos23Certificate103R1H8Core.value406_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host406 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host406).trans Erdos23Certificate103R1H8Core.value406_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host406 = 14291422779342678555283200 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host406).trans Erdos23Certificate103R1H8Core.value406_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host406 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host406).trans Erdos23Certificate103R1H8Core.value406_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host406 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host406).trans Erdos23Certificate103R1H8Core.value406_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host406 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host406).trans Erdos23Certificate103R1H8Core.value406_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host406 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host406).trans Erdos23Certificate103R1H8Core.value406_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host406 = -16559337682944000000000000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host406).trans Erdos23Certificate103R1H8Core.value406_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host406 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host406).trans Erdos23Certificate103R1H8Core.value406_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host406 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host406).trans Erdos23Certificate103R1H8Core.value406_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host406 = 466346261166650478835200 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host406).trans Erdos23Certificate103R1H8Core.value406_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host406 = 31700960175613919198400000 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host406).trans Erdos23Certificate103R1H8Core.value406_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host406 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host406).trans Erdos23Certificate103R1H8Core.value406_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host406 = -1547528455641600000000000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host406).trans Erdos23Certificate103R1H8Core.value406_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host406 = -2652255130376479961548800 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host406).trans Erdos23Certificate103R1H8Core.value406_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host406 = 0 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host406).trans Erdos23Certificate103R1H8Core.value406_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host406 = 3328905270129330589393920 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host406).trans Erdos23Certificate103R1H8Core.value406_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host406 = -57999494191897156970880 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host406).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked407 : score (matrix 8 0x32ce5b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host407 = matrix 8 0x32ce5b3 :=
    padded_eq 0x32ce5b3 Erdos23Certificate103R1H8Core.padding407 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host407 = -13649700879360000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host407).trans Erdos23Certificate103R1H8Core.value407_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host407 = 19802161152000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host407).trans Erdos23Certificate103R1H8Core.value407_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host407 = -11712760924320000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host407).trans Erdos23Certificate103R1H8Core.value407_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host407 = -38496905973392227267968000 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host407).trans Erdos23Certificate103R1H8Core.value407_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host407 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host407).trans Erdos23Certificate103R1H8Core.value407_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host407 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host407).trans Erdos23Certificate103R1H8Core.value407_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host407 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host407).trans Erdos23Certificate103R1H8Core.value407_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host407 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host407).trans Erdos23Certificate103R1H8Core.value407_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host407 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host407).trans Erdos23Certificate103R1H8Core.value407_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host407 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host407).trans Erdos23Certificate103R1H8Core.value407_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host407 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host407).trans Erdos23Certificate103R1H8Core.value407_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host407 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host407).trans Erdos23Certificate103R1H8Core.value407_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host407 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host407).trans Erdos23Certificate103R1H8Core.value407_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host407 = 7817752117440000000000000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host407).trans Erdos23Certificate103R1H8Core.value407_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host407 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host407).trans Erdos23Certificate103R1H8Core.value407_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host407 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host407).trans Erdos23Certificate103R1H8Core.value407_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host407 = -2221558697088000000000000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host407).trans Erdos23Certificate103R1H8Core.value407_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host407 = 58185495222685537742208000 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host407).trans Erdos23Certificate103R1H8Core.value407_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host407 = 0 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host407).trans Erdos23Certificate103R1H8Core.value407_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host407 = 0 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host407).trans Erdos23Certificate103R1H8Core.value407_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host407 = -57876972882689525760000 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host407).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked408 : score (matrix 8 0x4cce5b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host408 = matrix 8 0x4cce5b3 :=
    padded_eq 0x4cce5b3 Erdos23Certificate103R1H8Core.padding408 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host408 = -5958541487923200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host408).trans Erdos23Certificate103R1H8Core.value408_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host408 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host408).trans Erdos23Certificate103R1H8Core.value408_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host408 = 1371684549312000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host408).trans Erdos23Certificate103R1H8Core.value408_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host408 = -39392610659140215306286080 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host408).trans Erdos23Certificate103R1H8Core.value408_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host408 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host408).trans Erdos23Certificate103R1H8Core.value408_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host408 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host408).trans Erdos23Certificate103R1H8Core.value408_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host408 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host408).trans Erdos23Certificate103R1H8Core.value408_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host408 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host408).trans Erdos23Certificate103R1H8Core.value408_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host408 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host408).trans Erdos23Certificate103R1H8Core.value408_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host408 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host408).trans Erdos23Certificate103R1H8Core.value408_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host408 = 2858273284608000000000000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host408).trans Erdos23Certificate103R1H8Core.value408_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host408 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host408).trans Erdos23Certificate103R1H8Core.value408_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host408 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host408).trans Erdos23Certificate103R1H8Core.value408_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host408 = 3441365960256000000000000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host408).trans Erdos23Certificate103R1H8Core.value408_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host408 = 31384998068348878797600000 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host408).trans Erdos23Certificate103R1H8Core.value408_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host408 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host408).trans Erdos23Certificate103R1H8Core.value408_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host408 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host408).trans Erdos23Certificate103R1H8Core.value408_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host408 = 821028197751097448563200 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host408).trans Erdos23Certificate103R1H8Core.value408_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host408 = 0 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host408).trans Erdos23Certificate103R1H8Core.value408_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host408 = 5415507383647712821401600 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host408).trans Erdos23Certificate103R1H8Core.value408_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host408 = -58294703139726238721280 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host408).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked409 : score (matrix 8 0xccce5b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host409 = matrix 8 0xccce5b3 :=
    padded_eq 0xccce5b3 Erdos23Certificate103R1H8Core.padding409 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host409 = -11039758073856000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host409).trans Erdos23Certificate103R1H8Core.value409_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host409 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host409).trans Erdos23Certificate103R1H8Core.value409_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host409 = 1353870464256000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host409).trans Erdos23Certificate103R1H8Core.value409_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host409 = -81321596684624537937561600 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host409).trans Erdos23Certificate103R1H8Core.value409_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host409 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host409).trans Erdos23Certificate103R1H8Core.value409_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host409 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host409).trans Erdos23Certificate103R1H8Core.value409_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host409 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host409).trans Erdos23Certificate103R1H8Core.value409_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host409 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host409).trans Erdos23Certificate103R1H8Core.value409_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host409 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host409).trans Erdos23Certificate103R1H8Core.value409_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host409 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host409).trans Erdos23Certificate103R1H8Core.value409_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host409 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host409).trans Erdos23Certificate103R1H8Core.value409_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host409 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host409).trans Erdos23Certificate103R1H8Core.value409_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host409 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host409).trans Erdos23Certificate103R1H8Core.value409_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host409 = 12795562172160000000000000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host409).trans Erdos23Certificate103R1H8Core.value409_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host409 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host409).trans Erdos23Certificate103R1H8Core.value409_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host409 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host409).trans Erdos23Certificate103R1H8Core.value409_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host409 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host409).trans Erdos23Certificate103R1H8Core.value409_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host409 = -83297130003002454030950400 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host409).trans Erdos23Certificate103R1H8Core.value409_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host409 = 0 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host409).trans Erdos23Certificate103R1H8Core.value409_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host409 = 0 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host409).trans Erdos23Certificate103R1H8Core.value409_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host409 = -161509052125066991968512000 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host409).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checkedWindow405 (i : Fin 5) :
    score (matrix 8 (FlagHosts8.masks8[405 + i.val]?.getD 0)) < 0 := by
  fin_cases i
  · exact checked405
  · exact checked406
  · exact checked407
  · exact checked408
  · exact checked409
end Erdos23Certificate103R1H8
