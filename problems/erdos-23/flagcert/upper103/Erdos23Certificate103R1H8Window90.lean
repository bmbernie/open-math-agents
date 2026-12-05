import Erdos23Certificate103R1H8CoreBridge
import Erdos23Certificate103R1H8CoreHost90
import Erdos23Certificate103R1H8CoreHost91
import Erdos23Certificate103R1H8CoreHost92
import Erdos23Certificate103R1H8CoreHost93
import Erdos23Certificate103R1H8CoreHost94
import Erdos23Certificate103R1H8CoreHost95
import Erdos23Certificate103R1H8CoreHost96
import Erdos23Certificate103R1H8CoreHost97
import Erdos23Certificate103R1H8CoreHost98
import Erdos23Certificate103R1H8CoreHost99
import Erdos23Certificate103R1H8CoreHost100
import Erdos23Certificate103R1H8CoreHost101
import Erdos23Certificate103R1H8CoreHost102
import Erdos23Certificate103R1H8CoreHost103
import Erdos23Certificate103R1H8CoreHost104

namespace Erdos23Certificate103R1H8
open Erdos23Enumeration
set_option maxHeartbeats 400000
set_option maxRecDepth 12000

theorem checked90 : score (matrix 8 0x840e113) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host90 = matrix 8 0x840e113 :=
    padded_eq 0x840e113 Erdos23Certificate103R1H8Core.padding90 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host90 = -5670399748608000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host90).trans Erdos23Certificate103R1H8Core.value90_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host90 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host90).trans Erdos23Certificate103R1H8Core.value90_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host90 = -39271624704000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host90).trans Erdos23Certificate103R1H8Core.value90_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host90 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host90).trans Erdos23Certificate103R1H8Core.value90_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host90 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host90).trans Erdos23Certificate103R1H8Core.value90_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host90 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host90).trans Erdos23Certificate103R1H8Core.value90_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host90 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host90).trans Erdos23Certificate103R1H8Core.value90_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host90 = -5914676952928567466726400 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host90).trans Erdos23Certificate103R1H8Core.value90_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host90 = -17417483768184039289296000 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host90).trans Erdos23Certificate103R1H8Core.value90_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host90 = -36496155296682222511651200 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host90).trans Erdos23Certificate103R1H8Core.value90_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host90 = 29316714391143120586636800 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host90).trans Erdos23Certificate103R1H8Core.value90_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host90 = 1809377270850499713100800 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host90).trans Erdos23Certificate103R1H8Core.value90_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host90 = 12140269395782173694208000 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host90).trans Erdos23Certificate103R1H8Core.value90_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host90 = -3310485362212044858912000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host90).trans Erdos23Certificate103R1H8Core.value90_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host90 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host90).trans Erdos23Certificate103R1H8Core.value90_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host90 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host90).trans Erdos23Certificate103R1H8Core.value90_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host90 = 1841755856479194068467200 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host90).trans Erdos23Certificate103R1H8Core.value90_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host90 = -124321756159121172499200 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host90).trans Erdos23Certificate103R1H8Core.value90_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host90 = 438200395003069537194240 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host90).trans Erdos23Certificate103R1H8Core.value90_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host90 = 253482682297438232814720 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host90).trans Erdos23Certificate103R1H8Core.value90_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host90 = -23172994517922499466663040 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host90).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked91 : score (matrix 8 0xc00e113) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host91 = matrix 8 0xc00e113 :=
    padded_eq 0xc00e113 Erdos23Certificate103R1H8Core.padding91 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host91 = -4386277589529600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host91).trans Erdos23Certificate103R1H8Core.value91_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host91 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host91).trans Erdos23Certificate103R1H8Core.value91_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host91 = 1785608604864000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host91).trans Erdos23Certificate103R1H8Core.value91_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host91 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host91).trans Erdos23Certificate103R1H8Core.value91_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host91 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host91).trans Erdos23Certificate103R1H8Core.value91_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host91 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host91).trans Erdos23Certificate103R1H8Core.value91_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host91 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host91).trans Erdos23Certificate103R1H8Core.value91_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host91 = 6039497632154641933132800 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host91).trans Erdos23Certificate103R1H8Core.value91_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host91 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host91).trans Erdos23Certificate103R1H8Core.value91_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host91 = -4937072063388190593868800 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host91).trans Erdos23Certificate103R1H8Core.value91_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host91 = 2873436923425955358412800 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host91).trans Erdos23Certificate103R1H8Core.value91_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host91 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host91).trans Erdos23Certificate103R1H8Core.value91_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host91 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host91).trans Erdos23Certificate103R1H8Core.value91_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host91 = -1369354175996042263737600 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host91).trans Erdos23Certificate103R1H8Core.value91_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host91 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host91).trans Erdos23Certificate103R1H8Core.value91_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host91 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host91).trans Erdos23Certificate103R1H8Core.value91_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host91 = -3016001961007398947635200 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host91).trans Erdos23Certificate103R1H8Core.value91_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host91 = 640491626023200847555200 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host91).trans Erdos23Certificate103R1H8Core.value91_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host91 = 1465970841638921460827520 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host91).trans Erdos23Certificate103R1H8Core.value91_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host91 = 845376244053897066520320 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host91).trans Erdos23Certificate103R1H8Core.value91_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host91 = -58323917760615138792960 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host91).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked92 : score (matrix 8 0x36113) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host92 = matrix 8 0x36113 :=
    padded_eq 0x36113 Erdos23Certificate103R1H8Core.padding92 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host92 = -3190480321996800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host92).trans Erdos23Certificate103R1H8Core.value92_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host92 = 327835779072000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host92).trans Erdos23Certificate103R1H8Core.value92_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host92 = 473283302880000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host92).trans Erdos23Certificate103R1H8Core.value92_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host92 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host92).trans Erdos23Certificate103R1H8Core.value92_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host92 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host92).trans Erdos23Certificate103R1H8Core.value92_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host92 = -2617514691123646624665600 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host92).trans Erdos23Certificate103R1H8Core.value92_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host92 = 118406320394790427027200 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host92).trans Erdos23Certificate103R1H8Core.value92_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host92 = 5173059300408333357235200 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host92).trans Erdos23Certificate103R1H8Core.value92_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host92 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host92).trans Erdos23Certificate103R1H8Core.value92_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host92 = 98027684352000000000000 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host92).trans Erdos23Certificate103R1H8Core.value92_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host92 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host92).trans Erdos23Certificate103R1H8Core.value92_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host92 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host92).trans Erdos23Certificate103R1H8Core.value92_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host92 = -2688977795554724267635200 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host92).trans Erdos23Certificate103R1H8Core.value92_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host92 = -2925047274587877571411200 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host92).trans Erdos23Certificate103R1H8Core.value92_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host92 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host92).trans Erdos23Certificate103R1H8Core.value92_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host92 = -746394559906850086348800 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host92).trans Erdos23Certificate103R1H8Core.value92_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host92 = 736125542012723311296000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host92).trans Erdos23Certificate103R1H8Core.value92_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host92 = 123314110629681803055360 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host92).trans Erdos23Certificate103R1H8Core.value92_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host92 = 3702525435830318724853440 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host92).trans Erdos23Certificate103R1H8Core.value92_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host92 = 1357620422278845001848960 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host92).trans Erdos23Certificate103R1H8Core.value92_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host92 = -58216745311205924744640 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host92).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked93 : score (matrix 8 0x236113) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host93 = matrix 8 0x236113 :=
    padded_eq 0x236113 Erdos23Certificate103R1H8Core.padding93 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host93 = -1766721653222400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host93).trans Erdos23Certificate103R1H8Core.value93_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host93 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host93).trans Erdos23Certificate103R1H8Core.value93_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host93 = 255990182880000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host93).trans Erdos23Certificate103R1H8Core.value93_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host93 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host93).trans Erdos23Certificate103R1H8Core.value93_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host93 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host93).trans Erdos23Certificate103R1H8Core.value93_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host93 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host93).trans Erdos23Certificate103R1H8Core.value93_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host93 = -13899687665671786631846400 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host93).trans Erdos23Certificate103R1H8Core.value93_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host93 = 6995056167651542622307200 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host93).trans Erdos23Certificate103R1H8Core.value93_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host93 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host93).trans Erdos23Certificate103R1H8Core.value93_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host93 = -6327694852153157443996800 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host93).trans Erdos23Certificate103R1H8Core.value93_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host93 = 11264821270657948112486400 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host93).trans Erdos23Certificate103R1H8Core.value93_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host93 = 3345983447427980260358400 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host93).trans Erdos23Certificate103R1H8Core.value93_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host93 = -2868749850751308273484800 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host93).trans Erdos23Certificate103R1H8Core.value93_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host93 = -835102232342354674608000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host93).trans Erdos23Certificate103R1H8Core.value93_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host93 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host93).trans Erdos23Certificate103R1H8Core.value93_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host93 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host93).trans Erdos23Certificate103R1H8Core.value93_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host93 = 3076264912472706326227200 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host93).trans Erdos23Certificate103R1H8Core.value93_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host93 = -285397515118320628810560 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host93).trans Erdos23Certificate103R1H8Core.value93_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host93 = 1659007120047947461350720 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host93).trans Erdos23Certificate103R1H8Core.value93_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host93 = -672027760192458528979200 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host93).trans Erdos23Certificate103R1H8Core.value93_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host93 = -58258428313661398995840 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host93).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked94 : score (matrix 8 0x436113) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host94 = matrix 8 0x436113 :=
    padded_eq 0x436113 Erdos23Certificate103R1H8Core.padding94 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host94 = -432801483724800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host94).trans Erdos23Certificate103R1H8Core.value94_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host94 = 283830976512000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host94).trans Erdos23Certificate103R1H8Core.value94_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host94 = 511706063520000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host94).trans Erdos23Certificate103R1H8Core.value94_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host94 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host94).trans Erdos23Certificate103R1H8Core.value94_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host94 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host94).trans Erdos23Certificate103R1H8Core.value94_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host94 = -944601666401394279792000 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host94).trans Erdos23Certificate103R1H8Core.value94_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host94 = -6160151658469850495827200 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host94).trans Erdos23Certificate103R1H8Core.value94_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host94 = -580915657809818054582400 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host94).trans Erdos23Certificate103R1H8Core.value94_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host94 = -723057486002405939347200 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host94).trans Erdos23Certificate103R1H8Core.value94_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host94 = 1582526301078106863187200 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host94).trans Erdos23Certificate103R1H8Core.value94_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host94 = 7268323930931962941235200 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host94).trans Erdos23Certificate103R1H8Core.value94_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host94 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host94).trans Erdos23Certificate103R1H8Core.value94_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host94 = -2279007403579216426608000 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host94).trans Erdos23Certificate103R1H8Core.value94_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host94 = 12010134236246712192000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host94).trans Erdos23Certificate103R1H8Core.value94_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host94 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host94).trans Erdos23Certificate103R1H8Core.value94_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host94 = 168976485788938552454400 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host94).trans Erdos23Certificate103R1H8Core.value94_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host94 = -859966477999413685804800 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host94).trans Erdos23Certificate103R1H8Core.value94_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host94 = -633868694907305933087040 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host94).trans Erdos23Certificate103R1H8Core.value94_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host94 = 1916646578894104559750880 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host94).trans Erdos23Certificate103R1H8Core.value94_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host94 = 812089635603098717650560 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host94).trans Erdos23Certificate103R1H8Core.value94_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host94 = -58260422329746468578400 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host94).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked95 : score (matrix 8 0xc36113) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host95 = matrix 8 0xc36113 :=
    padded_eq 0xc36113 Erdos23Certificate103R1H8Core.padding95 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host95 = 1900857923020800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host95).trans Erdos23Certificate103R1H8Core.value95_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host95 = 239826173952000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host95).trans Erdos23Certificate103R1H8Core.value95_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host95 = -1065347827776000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host95).trans Erdos23Certificate103R1H8Core.value95_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host95 = -878243195977503339422880 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host95).trans Erdos23Certificate103R1H8Core.value95_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host95 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host95).trans Erdos23Certificate103R1H8Core.value95_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host95 = 2062093480834580093836800 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host95).trans Erdos23Certificate103R1H8Core.value95_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host95 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host95).trans Erdos23Certificate103R1H8Core.value95_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host95 = -872777699877386820384000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host95).trans Erdos23Certificate103R1H8Core.value95_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host95 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host95).trans Erdos23Certificate103R1H8Core.value95_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host95 = 222447437568000000000000 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host95).trans Erdos23Certificate103R1H8Core.value95_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host95 = -4571203832361607849862400 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host95).trans Erdos23Certificate103R1H8Core.value95_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host95 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host95).trans Erdos23Certificate103R1H8Core.value95_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host95 = -3869172246656320715577600 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host95).trans Erdos23Certificate103R1H8Core.value95_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host95 = 14718091833316391620320000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host95).trans Erdos23Certificate103R1H8Core.value95_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host95 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host95).trans Erdos23Certificate103R1H8Core.value95_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host95 = -4380182612282842322976000 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host95).trans Erdos23Certificate103R1H8Core.value95_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host95 = -6224668823985688828108800 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host95).trans Erdos23Certificate103R1H8Core.value95_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host95 = -726801459770692178440320 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host95).trans Erdos23Certificate103R1H8Core.value95_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host95 = 3822416171884450020697920 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host95).trans Erdos23Certificate103R1H8Core.value95_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host95 = -435615080848288483163520 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host95).trans Erdos23Certificate103R1H8Core.value95_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host95 = -58279758960108803080800 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host95).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked96 : score (matrix 8 0x1036113) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host96 = matrix 8 0x1036113 :=
    padded_eq 0x1036113 Erdos23Certificate103R1H8Core.padding96 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host96 = -1123899486336000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host96).trans Erdos23Certificate103R1H8Core.value96_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host96 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host96).trans Erdos23Certificate103R1H8Core.value96_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host96 = 692652074688000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host96).trans Erdos23Certificate103R1H8Core.value96_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host96 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host96).trans Erdos23Certificate103R1H8Core.value96_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host96 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host96).trans Erdos23Certificate103R1H8Core.value96_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host96 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host96).trans Erdos23Certificate103R1H8Core.value96_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host96 = -14597370562411736002713600 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host96).trans Erdos23Certificate103R1H8Core.value96_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host96 = 5426463901472015282265600 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host96).trans Erdos23Certificate103R1H8Core.value96_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host96 = 3788850280039290163497600 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host96).trans Erdos23Certificate103R1H8Core.value96_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host96 = -121544386890067983052800 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host96).trans Erdos23Certificate103R1H8Core.value96_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host96 = 13683351031883513052480000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host96).trans Erdos23Certificate103R1H8Core.value96_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host96 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host96).trans Erdos23Certificate103R1H8Core.value96_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host96 = -1867299357176738739417600 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host96).trans Erdos23Certificate103R1H8Core.value96_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host96 = -7423469605438819649664000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host96).trans Erdos23Certificate103R1H8Core.value96_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host96 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host96).trans Erdos23Certificate103R1H8Core.value96_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host96 = -3658132732868054864208000 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host96).trans Erdos23Certificate103R1H8Core.value96_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host96 = 1656829763222925478694400 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host96).trans Erdos23Certificate103R1H8Core.value96_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host96 = 508306092528592801816320 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host96).trans Erdos23Certificate103R1H8Core.value96_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host96 = 3324029092078300389564000 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host96).trans Erdos23Certificate103R1H8Core.value96_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host96 = -347094835824200329199040 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host96).trans Erdos23Certificate103R1H8Core.value96_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host96 = -58328731032980399937120 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host96).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked97 : score (matrix 8 0x1236113) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host97 = matrix 8 0x1236113 :=
    padded_eq 0x1236113 Erdos23Certificate103R1H8Core.padding97 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host97 = -40426833945600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host97).trans Erdos23Certificate103R1H8Core.value97_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host97 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host97).trans Erdos23Certificate103R1H8Core.value97_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host97 = 495292392768000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host97).trans Erdos23Certificate103R1H8Core.value97_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host97 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host97).trans Erdos23Certificate103R1H8Core.value97_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host97 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host97).trans Erdos23Certificate103R1H8Core.value97_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host97 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host97).trans Erdos23Certificate103R1H8Core.value97_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host97 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host97).trans Erdos23Certificate103R1H8Core.value97_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host97 = -12898003949355251865484800 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host97).trans Erdos23Certificate103R1H8Core.value97_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host97 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host97).trans Erdos23Certificate103R1H8Core.value97_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host97 = 2078674272010204871299200 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host97).trans Erdos23Certificate103R1H8Core.value97_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host97 = 3398950581952013588332800 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host97).trans Erdos23Certificate103R1H8Core.value97_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host97 = 2686329541339296879283200 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host97).trans Erdos23Certificate103R1H8Core.value97_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host97 = -3469357148477304525465600 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host97).trans Erdos23Certificate103R1H8Core.value97_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host97 = -1817179111232850871891200 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host97).trans Erdos23Certificate103R1H8Core.value97_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host97 = 6585857149886413010841600 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host97).trans Erdos23Certificate103R1H8Core.value97_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host97 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host97).trans Erdos23Certificate103R1H8Core.value97_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host97 = 689155605533624622048000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host97).trans Erdos23Certificate103R1H8Core.value97_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host97 = -167389665254027474321280 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host97).trans Erdos23Certificate103R1H8Core.value97_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host97 = 2148104281231402885635840 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host97).trans Erdos23Certificate103R1H8Core.value97_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host97 = 251762624587173857005440 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host97).trans Erdos23Certificate103R1H8Core.value97_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host97 = -58230258956905022716800 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host97).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked98 : score (matrix 8 0x1836113) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host98 = matrix 8 0x1836113 :=
    padded_eq 0x1836113 Erdos23Certificate103R1H8Core.padding98 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host98 = 448800162739200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host98).trans Erdos23Certificate103R1H8Core.value98_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host98 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host98).trans Erdos23Certificate103R1H8Core.value98_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host98 = -475902949920000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host98).trans Erdos23Certificate103R1H8Core.value98_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host98 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host98).trans Erdos23Certificate103R1H8Core.value98_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host98 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host98).trans Erdos23Certificate103R1H8Core.value98_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host98 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host98).trans Erdos23Certificate103R1H8Core.value98_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host98 = -4951518954228840858422400 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host98).trans Erdos23Certificate103R1H8Core.value98_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host98 = -1591478114229123837292800 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host98).trans Erdos23Certificate103R1H8Core.value98_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host98 = 7881973359382604803291200 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host98).trans Erdos23Certificate103R1H8Core.value98_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host98 = -9087237016511015478672000 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host98).trans Erdos23Certificate103R1H8Core.value98_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host98 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host98).trans Erdos23Certificate103R1H8Core.value98_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host98 = 3223496716333073073446400 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host98).trans Erdos23Certificate103R1H8Core.value98_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host98 = -706607076700748575872000 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host98).trans Erdos23Certificate103R1H8Core.value98_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host98 = 5175695058530390528419200 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host98).trans Erdos23Certificate103R1H8Core.value98_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host98 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host98).trans Erdos23Certificate103R1H8Core.value98_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host98 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host98).trans Erdos23Certificate103R1H8Core.value98_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host98 = -1177229474122886621510400 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host98).trans Erdos23Certificate103R1H8Core.value98_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host98 = 1624459570261790534428800 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host98).trans Erdos23Certificate103R1H8Core.value98_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host98 = 501121437831466593492960 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host98).trans Erdos23Certificate103R1H8Core.value98_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host98 = -923817304064529966439680 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host98).trans Erdos23Certificate103R1H8Core.value98_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host98 = -58244584698619805130720 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host98).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked99 : score (matrix 8 0x3036113) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host99 = matrix 8 0x3036113 :=
    padded_eq 0x3036113 Erdos23Certificate103R1H8Core.padding99 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host99 = 64731308544000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host99).trans Erdos23Certificate103R1H8Core.value99_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host99 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host99).trans Erdos23Certificate103R1H8Core.value99_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host99 = -129932275200000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host99).trans Erdos23Certificate103R1H8Core.value99_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host99 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host99).trans Erdos23Certificate103R1H8Core.value99_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host99 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host99).trans Erdos23Certificate103R1H8Core.value99_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host99 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host99).trans Erdos23Certificate103R1H8Core.value99_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host99 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host99).trans Erdos23Certificate103R1H8Core.value99_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host99 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host99).trans Erdos23Certificate103R1H8Core.value99_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host99 = 3964717565768560465958400 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host99).trans Erdos23Certificate103R1H8Core.value99_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host99 = 148298291712000000000000 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host99).trans Erdos23Certificate103R1H8Core.value99_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host99 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host99).trans Erdos23Certificate103R1H8Core.value99_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host99 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host99).trans Erdos23Certificate103R1H8Core.value99_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host99 = -4541301587748713835110400 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host99).trans Erdos23Certificate103R1H8Core.value99_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host99 = 2438170958054067646080000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host99).trans Erdos23Certificate103R1H8Core.value99_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host99 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host99).trans Erdos23Certificate103R1H8Core.value99_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host99 = -3030626657280535590297600 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host99).trans Erdos23Certificate103R1H8Core.value99_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host99 = -8592188299343142967296000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host99).trans Erdos23Certificate103R1H8Core.value99_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host99 = 209135536754789881658880 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host99).trans Erdos23Certificate103R1H8Core.value99_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host99 = 9060985786266445456116480 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host99).trans Erdos23Certificate103R1H8Core.value99_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host99 = 349757393307474870708480 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host99).trans Erdos23Certificate103R1H8Core.value99_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host99 = -58251979165054072181760 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host99).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked100 : score (matrix 8 0x2466113) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host100 = matrix 8 0x2466113 :=
    padded_eq 0x2466113 Erdos23Certificate103R1H8Core.padding100 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host100 = -3329605309132800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host100).trans Erdos23Certificate103R1H8Core.value100_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host100 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host100).trans Erdos23Certificate103R1H8Core.value100_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host100 = -429311735424000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host100).trans Erdos23Certificate103R1H8Core.value100_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host100 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host100).trans Erdos23Certificate103R1H8Core.value100_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host100 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host100).trans Erdos23Certificate103R1H8Core.value100_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host100 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host100).trans Erdos23Certificate103R1H8Core.value100_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host100 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host100).trans Erdos23Certificate103R1H8Core.value100_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host100 = 2914325750460609869875200 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host100).trans Erdos23Certificate103R1H8Core.value100_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host100 = -1946408139241690591929600 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host100).trans Erdos23Certificate103R1H8Core.value100_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host100 = 1451257247232092495462400 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host100).trans Erdos23Certificate103R1H8Core.value100_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host100 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host100).trans Erdos23Certificate103R1H8Core.value100_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host100 = -6468465496443766986470400 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host100).trans Erdos23Certificate103R1H8Core.value100_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host100 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host100).trans Erdos23Certificate103R1H8Core.value100_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host100 = -900705752757949889548800 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host100).trans Erdos23Certificate103R1H8Core.value100_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host100 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host100).trans Erdos23Certificate103R1H8Core.value100_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host100 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host100).trans Erdos23Certificate103R1H8Core.value100_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host100 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host100).trans Erdos23Certificate103R1H8Core.value100_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host100 = 7968470000783770055178240 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host100).trans Erdos23Certificate103R1H8Core.value100_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host100 = -885421583507014771553280 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host100).trans Erdos23Certificate103R1H8Core.value100_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host100 = 1567773496021457035365120 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host100).trans Erdos23Certificate103R1H8Core.value100_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host100 = -58091522009292783621120 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host100).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked101 : score (matrix 8 0x4036113) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host101 = matrix 8 0x4036113 :=
    padded_eq 0x4036113 Erdos23Certificate103R1H8Core.padding101 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host101 = -4110979474713600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host101).trans Erdos23Certificate103R1H8Core.value101_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host101 = 283830976512000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host101).trans Erdos23Certificate103R1H8Core.value101_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host101 = 1144500849504000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host101).trans Erdos23Certificate103R1H8Core.value101_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host101 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host101).trans Erdos23Certificate103R1H8Core.value101_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host101 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host101).trans Erdos23Certificate103R1H8Core.value101_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host101 = -1899688202650759459776000 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host101).trans Erdos23Certificate103R1H8Core.value101_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host101 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host101).trans Erdos23Certificate103R1H8Core.value101_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host101 = 2436001913598344944070400 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host101).trans Erdos23Certificate103R1H8Core.value101_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host101 = -12025454301996360347203200 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host101).trans Erdos23Certificate103R1H8Core.value101_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host101 = 2432381353216534653120000 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host101).trans Erdos23Certificate103R1H8Core.value101_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host101 = 6561486860916233785766400 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host101).trans Erdos23Certificate103R1H8Core.value101_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host101 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host101).trans Erdos23Certificate103R1H8Core.value101_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host101 = -2984653426459589388288000 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host101).trans Erdos23Certificate103R1H8Core.value101_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host101 = 1715640082250234584051200 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host101).trans Erdos23Certificate103R1H8Core.value101_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host101 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host101).trans Erdos23Certificate103R1H8Core.value101_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host101 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host101).trans Erdos23Certificate103R1H8Core.value101_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host101 = 2210292829230345916531200 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host101).trans Erdos23Certificate103R1H8Core.value101_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host101 = 145281162952630990851840 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host101).trans Erdos23Certificate103R1H8Core.value101_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host101 = 1535159834380920750846720 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host101).trans Erdos23Certificate103R1H8Core.value101_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host101 = 2497913920088651890794240 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host101).trans Erdos23Certificate103R1H8Core.value101_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host101 = -58285623170411679235200 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host101).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked102 : score (matrix 8 0x4236113) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host102 = matrix 8 0x4236113 :=
    padded_eq 0x4236113 Erdos23Certificate103R1H8Core.padding102 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host102 = -2638316005401600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host102).trans Erdos23Certificate103R1H8Core.value102_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host102 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host102).trans Erdos23Certificate103R1H8Core.value102_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host102 = 639782648544000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host102).trans Erdos23Certificate103R1H8Core.value102_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host102 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host102).trans Erdos23Certificate103R1H8Core.value102_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host102 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host102).trans Erdos23Certificate103R1H8Core.value102_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host102 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host102).trans Erdos23Certificate103R1H8Core.value102_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host102 = -16893544258550464102944000 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host102).trans Erdos23Certificate103R1H8Core.value102_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host102 = -2617064339116863271766400 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host102).trans Erdos23Certificate103R1H8Core.value102_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host102 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host102).trans Erdos23Certificate103R1H8Core.value102_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host102 = -2407008118763215287993600 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host102).trans Erdos23Certificate103R1H8Core.value102_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host102 = 2267412408084896050060800 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host102).trans Erdos23Certificate103R1H8Core.value102_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host102 = 15105236624991975163104000 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host102).trans Erdos23Certificate103R1H8Core.value102_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host102 = -3416899101342520055731200 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host102).trans Erdos23Certificate103R1H8Core.value102_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host102 = 65180242710836672448000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host102).trans Erdos23Certificate103R1H8Core.value102_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host102 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host102).trans Erdos23Certificate103R1H8Core.value102_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host102 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host102).trans Erdos23Certificate103R1H8Core.value102_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host102 = 7781921404421428601452800 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host102).trans Erdos23Certificate103R1H8Core.value102_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host102 = 969578653813164751642560 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host102).trans Erdos23Certificate103R1H8Core.value102_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host102 = 1150167272817673497749760 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host102).trans Erdos23Certificate103R1H8Core.value102_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host102 = -64565304018130697414400 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host102).trans Erdos23Certificate103R1H8Core.value102_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host102 = -58117871808818679391680 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host102).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked103 : score (matrix 8 0x4436113) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host103 = matrix 8 0x4436113 :=
    padded_eq 0x4436113 Erdos23Certificate103R1H8Core.padding103 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host103 = -766510401254400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host103).trans Erdos23Certificate103R1H8Core.value103_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host103 = 239826173952000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host103).trans Erdos23Certificate103R1H8Core.value103_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host103 = -29186347488000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host103).trans Erdos23Certificate103R1H8Core.value103_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host103 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host103).trans Erdos23Certificate103R1H8Core.value103_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host103 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host103).trans Erdos23Certificate103R1H8Core.value103_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host103 = -1981191243683970153504000 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host103).trans Erdos23Certificate103R1H8Core.value103_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host103 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host103).trans Erdos23Certificate103R1H8Core.value103_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host103 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host103).trans Erdos23Certificate103R1H8Core.value103_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host103 = -8216303717433729003609600 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host103).trans Erdos23Certificate103R1H8Core.value103_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host103 = -423608177739888324518400 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host103).trans Erdos23Certificate103R1H8Core.value103_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host103 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host103).trans Erdos23Certificate103R1H8Core.value103_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host103 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host103).trans Erdos23Certificate103R1H8Core.value103_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host103 = -2042634019613752961625600 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host103).trans Erdos23Certificate103R1H8Core.value103_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host103 = 11712383593879662958771200 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host103).trans Erdos23Certificate103R1H8Core.value103_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host103 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host103).trans Erdos23Certificate103R1H8Core.value103_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host103 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host103).trans Erdos23Certificate103R1H8Core.value103_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host103 = -2432467354670699948467200 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host103).trans Erdos23Certificate103R1H8Core.value103_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host103 = -86601309631433404110720 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host103).trans Erdos23Certificate103R1H8Core.value103_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host103 = 3306507266015975255011200 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host103).trans Erdos23Certificate103R1H8Core.value103_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host103 = 661529447988758617996800 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host103).trans Erdos23Certificate103R1H8Core.value103_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host103 = -58256089679476964056320 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host103).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked104 : score (matrix 8 0x8236113) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host104 = matrix 8 0x8236113 :=
    padded_eq 0x8236113 Erdos23Certificate103R1H8Core.padding104 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host104 = -1072439817753600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host104).trans Erdos23Certificate103R1H8Core.value104_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host104 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host104).trans Erdos23Certificate103R1H8Core.value104_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host104 = -269743277856000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host104).trans Erdos23Certificate103R1H8Core.value104_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host104 = -752656435276385467537920 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host104).trans Erdos23Certificate103R1H8Core.value104_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host104 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host104).trans Erdos23Certificate103R1H8Core.value104_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host104 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host104).trans Erdos23Certificate103R1H8Core.value104_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host104 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host104).trans Erdos23Certificate103R1H8Core.value104_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host104 = -919084181001161167238400 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host104).trans Erdos23Certificate103R1H8Core.value104_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host104 = -4537894388127996808022400 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host104).trans Erdos23Certificate103R1H8Core.value104_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host104 = -1760439816818794651161600 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host104).trans Erdos23Certificate103R1H8Core.value104_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host104 = 7473671615966522018745600 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host104).trans Erdos23Certificate103R1H8Core.value104_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host104 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host104).trans Erdos23Certificate103R1H8Core.value104_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host104 = -1564014149837193128428800 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host104).trans Erdos23Certificate103R1H8Core.value104_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host104 = -3719541915088831777804800 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host104).trans Erdos23Certificate103R1H8Core.value104_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host104 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host104).trans Erdos23Certificate103R1H8Core.value104_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host104 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host104).trans Erdos23Certificate103R1H8Core.value104_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host104 = 2825849411936824716403200 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host104).trans Erdos23Certificate103R1H8Core.value104_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host104 = 974139067756176784832640 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host104).trans Erdos23Certificate103R1H8Core.value104_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host104 = 1907057595262609989127680 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host104).trans Erdos23Certificate103R1H8Core.value104_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host104 = 1356918689281785058876800 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host104).trans Erdos23Certificate103R1H8Core.value104_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host104 = -58177601556044432208000 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host104).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checkedWindow90 (i : Fin 15) :
    score (matrix 8 (FlagHosts8.masks8[90 + i.val]?.getD 0)) < 0 := by
  fin_cases i
  · exact checked90
  · exact checked91
  · exact checked92
  · exact checked93
  · exact checked94
  · exact checked95
  · exact checked96
  · exact checked97
  · exact checked98
  · exact checked99
  · exact checked100
  · exact checked101
  · exact checked102
  · exact checked103
  · exact checked104
end Erdos23Certificate103R1H8
