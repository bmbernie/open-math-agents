import Erdos23Certificate103R1H8CoreBridge
import Erdos23Certificate103R1H8CoreHost15
import Erdos23Certificate103R1H8CoreHost16
import Erdos23Certificate103R1H8CoreHost17
import Erdos23Certificate103R1H8CoreHost18
import Erdos23Certificate103R1H8CoreHost19
import Erdos23Certificate103R1H8CoreHost20
import Erdos23Certificate103R1H8CoreHost21
import Erdos23Certificate103R1H8CoreHost22
import Erdos23Certificate103R1H8CoreHost23
import Erdos23Certificate103R1H8CoreHost24
import Erdos23Certificate103R1H8CoreHost25
import Erdos23Certificate103R1H8CoreHost26
import Erdos23Certificate103R1H8CoreHost27
import Erdos23Certificate103R1H8CoreHost28
import Erdos23Certificate103R1H8CoreHost29

namespace Erdos23Certificate103R1H8
open Erdos23Enumeration
set_option maxHeartbeats 400000
set_option maxRecDepth 12000

theorem checked15 : score (matrix 8 0x10461) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host15 = matrix 8 0x10461 :=
    padded_eq 0x10461 Erdos23Certificate103R1H8Core.padding15 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host15 = -26724507833203200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host15).trans Erdos23Certificate103R1H8Core.value15_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host15 = 1091319103488000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host15).trans Erdos23Certificate103R1H8Core.value15_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host15 = 719509920192000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host15).trans Erdos23Certificate103R1H8Core.value15_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host15 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host15).trans Erdos23Certificate103R1H8Core.value15_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host15 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host15).trans Erdos23Certificate103R1H8Core.value15_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host15 = -1686587582702342380300800 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host15).trans Erdos23Certificate103R1H8Core.value15_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host15 = 14603757455581985817216000 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host15).trans Erdos23Certificate103R1H8Core.value15_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host15 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host15).trans Erdos23Certificate103R1H8Core.value15_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host15 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host15).trans Erdos23Certificate103R1H8Core.value15_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host15 = -3545862984520354287648000 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host15).trans Erdos23Certificate103R1H8Core.value15_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host15 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host15).trans Erdos23Certificate103R1H8Core.value15_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host15 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host15).trans Erdos23Certificate103R1H8Core.value15_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host15 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host15).trans Erdos23Certificate103R1H8Core.value15_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host15 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host15).trans Erdos23Certificate103R1H8Core.value15_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host15 = -716515782114877267608000 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host15).trans Erdos23Certificate103R1H8Core.value15_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host15 = 12655058119755972429340800 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host15).trans Erdos23Certificate103R1H8Core.value15_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host15 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host15).trans Erdos23Certificate103R1H8Core.value15_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host15 = -82463991992107194580800 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host15).trans Erdos23Certificate103R1H8Core.value15_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host15 = -133258559758819878513600 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host15).trans Erdos23Certificate103R1H8Core.value15_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host15 = 3761305626311188967521920 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host15).trans Erdos23Certificate103R1H8Core.value15_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host15 = -58246508962553794572480 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host15).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked16 : score (matrix 8 0x410461) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host16 = matrix 8 0x410461 :=
    padded_eq 0x410461 Erdos23Certificate103R1H8Core.padding16 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host16 = -19299745357056000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host16).trans Erdos23Certificate103R1H8Core.value16_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host16 = 83609124864000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host16).trans Erdos23Certificate103R1H8Core.value16_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host16 = 916125537792000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host16).trans Erdos23Certificate103R1H8Core.value16_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host16 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host16).trans Erdos23Certificate103R1H8Core.value16_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host16 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host16).trans Erdos23Certificate103R1H8Core.value16_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host16 = -2255120564934335553907200 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host16).trans Erdos23Certificate103R1H8Core.value16_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host16 = 59469205177729265895475200 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host16).trans Erdos23Certificate103R1H8Core.value16_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host16 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host16).trans Erdos23Certificate103R1H8Core.value16_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host16 = 21511289990061706354272000 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host16).trans Erdos23Certificate103R1H8Core.value16_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host16 = -8283430757530056117427200 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host16).trans Erdos23Certificate103R1H8Core.value16_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host16 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host16).trans Erdos23Certificate103R1H8Core.value16_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host16 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host16).trans Erdos23Certificate103R1H8Core.value16_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host16 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host16).trans Erdos23Certificate103R1H8Core.value16_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host16 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host16).trans Erdos23Certificate103R1H8Core.value16_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host16 = 4650053035962046841203200 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host16).trans Erdos23Certificate103R1H8Core.value16_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host16 = -58225079758593504839443200 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host16).trans Erdos23Certificate103R1H8Core.value16_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host16 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host16).trans Erdos23Certificate103R1H8Core.value16_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host16 = 587269280193920301903360 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host16).trans Erdos23Certificate103R1H8Core.value16_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host16 = -632389371763257972432000 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host16).trans Erdos23Certificate103R1H8Core.value16_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host16 = 1419825919834228286872320 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host16).trans Erdos23Certificate103R1H8Core.value16_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host16 = -58387743439986803483520 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host16).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked17 : score (matrix 8 0x810461) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host17 = matrix 8 0x810461 :=
    padded_eq 0x810461 Erdos23Certificate103R1H8Core.padding17 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host17 = -21185874965260800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host17).trans Erdos23Certificate103R1H8Core.value17_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host17 = 457649946624000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host17).trans Erdos23Certificate103R1H8Core.value17_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host17 = 2192323727232000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host17).trans Erdos23Certificate103R1H8Core.value17_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host17 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host17).trans Erdos23Certificate103R1H8Core.value17_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host17 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host17).trans Erdos23Certificate103R1H8Core.value17_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host17 = 1616145860179644763401600 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host17).trans Erdos23Certificate103R1H8Core.value17_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host17 = 8238326681578246282713600 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host17).trans Erdos23Certificate103R1H8Core.value17_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host17 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host17).trans Erdos23Certificate103R1H8Core.value17_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host17 = 32761249581193881315638400 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host17).trans Erdos23Certificate103R1H8Core.value17_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host17 = 4010862797994168986457600 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host17).trans Erdos23Certificate103R1H8Core.value17_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host17 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host17).trans Erdos23Certificate103R1H8Core.value17_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host17 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host17).trans Erdos23Certificate103R1H8Core.value17_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host17 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host17).trans Erdos23Certificate103R1H8Core.value17_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host17 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host17).trans Erdos23Certificate103R1H8Core.value17_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host17 = -1308638899241554457452800 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host17).trans Erdos23Certificate103R1H8Core.value17_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host17 = -28299959354203191720432000 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host17).trans Erdos23Certificate103R1H8Core.value17_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host17 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host17).trans Erdos23Certificate103R1H8Core.value17_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host17 = 73908516907682538897600 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host17).trans Erdos23Certificate103R1H8Core.value17_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host17 = 250640291956948999761600 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host17).trans Erdos23Certificate103R1H8Core.value17_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host17 = 1135125420000975165748800 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host17).trans Erdos23Certificate103R1H8Core.value17_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host17 = -58240395037998125265600 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host17).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked18 : score (matrix 8 0x2010461) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host18 = matrix 8 0x2010461 :=
    padded_eq 0x2010461 Erdos23Certificate103R1H8Core.padding18 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host18 = -21367637104435200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host18).trans Erdos23Certificate103R1H8Core.value18_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host18 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host18).trans Erdos23Certificate103R1H8Core.value18_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host18 = 582619586592000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host18).trans Erdos23Certificate103R1H8Core.value18_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host18 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host18).trans Erdos23Certificate103R1H8Core.value18_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host18 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host18).trans Erdos23Certificate103R1H8Core.value18_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host18 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host18).trans Erdos23Certificate103R1H8Core.value18_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host18 = -49491216582212970875923200 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host18).trans Erdos23Certificate103R1H8Core.value18_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host18 = 4025188731366159440486400 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host18).trans Erdos23Certificate103R1H8Core.value18_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host18 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host18).trans Erdos23Certificate103R1H8Core.value18_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host18 = 45607801201895696185209600 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host18).trans Erdos23Certificate103R1H8Core.value18_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host18 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host18).trans Erdos23Certificate103R1H8Core.value18_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host18 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host18).trans Erdos23Certificate103R1H8Core.value18_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host18 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host18).trans Erdos23Certificate103R1H8Core.value18_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host18 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host18).trans Erdos23Certificate103R1H8Core.value18_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host18 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host18).trans Erdos23Certificate103R1H8Core.value18_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host18 = 4734601637425739038483200 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host18).trans Erdos23Certificate103R1H8Core.value18_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host18 = 13570842506841219337651200 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host18).trans Erdos23Certificate103R1H8Core.value18_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host18 = 336346108870432586670720 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host18).trans Erdos23Certificate103R1H8Core.value18_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host18 = 159417919395825575529600 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host18).trans Erdos23Certificate103R1H8Core.value18_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host18 = 1783822085159061346066560 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host18).trans Erdos23Certificate103R1H8Core.value18_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host18 = -58213909102037365825920 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host18).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked19 : score (matrix 8 0x8010461) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host19 = matrix 8 0x8010461 :=
    padded_eq 0x8010461 Erdos23Certificate103R1H8Core.padding19 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host19 = -23383223174822400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host19).trans Erdos23Certificate103R1H8Core.value19_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host19 = 831690768384000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host19).trans Erdos23Certificate103R1H8Core.value19_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host19 = -916421915904000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host19).trans Erdos23Certificate103R1H8Core.value19_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host19 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host19).trans Erdos23Certificate103R1H8Core.value19_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host19 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host19).trans Erdos23Certificate103R1H8Core.value19_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host19 = 1577060127031283901062400 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host19).trans Erdos23Certificate103R1H8Core.value19_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host19 = -2757140762554984560364800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host19).trans Erdos23Certificate103R1H8Core.value19_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host19 = 6199124015104755238886400 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host19).trans Erdos23Certificate103R1H8Core.value19_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host19 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host19).trans Erdos23Certificate103R1H8Core.value19_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host19 = 3041066740016308972896000 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host19).trans Erdos23Certificate103R1H8Core.value19_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host19 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host19).trans Erdos23Certificate103R1H8Core.value19_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host19 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host19).trans Erdos23Certificate103R1H8Core.value19_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host19 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host19).trans Erdos23Certificate103R1H8Core.value19_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host19 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host19).trans Erdos23Certificate103R1H8Core.value19_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host19 = -139828612206956634686400 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host19).trans Erdos23Certificate103R1H8Core.value19_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host19 = 2095534351129830887088000 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host19).trans Erdos23Certificate103R1H8Core.value19_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host19 = 11044458095337188774937600 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host19).trans Erdos23Certificate103R1H8Core.value19_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host19 = 217732268745578670752640 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host19).trans Erdos23Certificate103R1H8Core.value19_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host19 = 836958772652739590545920 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host19).trans Erdos23Certificate103R1H8Core.value19_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host19 = 1294728349129278718859520 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host19).trans Erdos23Certificate103R1H8Core.value19_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host19 = -58260977957376440022720 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host19).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked20 : score (matrix 8 0x20461) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host20 = matrix 8 0x20461 :=
    padded_eq 0x20461 Erdos23Certificate103R1H8Core.padding20 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host20 = -26079682785177600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host20).trans Erdos23Certificate103R1H8Core.value20_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host20 = 1348747198464000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host20).trans Erdos23Certificate103R1H8Core.value20_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host20 = 2706224451264000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host20).trans Erdos23Certificate103R1H8Core.value20_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host20 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host20).trans Erdos23Certificate103R1H8Core.value20_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host20 = -1048485084576000000000000 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host20).trans Erdos23Certificate103R1H8Core.value20_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host20 = 13550815095517405641052800 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host20).trans Erdos23Certificate103R1H8Core.value20_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host20 = 5412485463879084757689600 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host20).trans Erdos23Certificate103R1H8Core.value20_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host20 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host20).trans Erdos23Certificate103R1H8Core.value20_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host20 = -7357025511580897403913600 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host20).trans Erdos23Certificate103R1H8Core.value20_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host20 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host20).trans Erdos23Certificate103R1H8Core.value20_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host20 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host20).trans Erdos23Certificate103R1H8Core.value20_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host20 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host20).trans Erdos23Certificate103R1H8Core.value20_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host20 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host20).trans Erdos23Certificate103R1H8Core.value20_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host20 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host20).trans Erdos23Certificate103R1H8Core.value20_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host20 = -1699247395915145948534400 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host20).trans Erdos23Certificate103R1H8Core.value20_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host20 = 8336700568527326970969600 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host20).trans Erdos23Certificate103R1H8Core.value20_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host20 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host20).trans Erdos23Certificate103R1H8Core.value20_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host20 = 836518949464916062371840 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host20).trans Erdos23Certificate103R1H8Core.value20_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host20 = 2146461554979767083507200 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host20).trans Erdos23Certificate103R1H8Core.value20_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host20 = 1788453066704698280007360 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host20).trans Erdos23Certificate103R1H8Core.value20_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host20 = -58034428448444556849600 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host20).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked21 : score (matrix 8 0x820461) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host21 = matrix 8 0x820461 :=
    padded_eq 0x820461 Erdos23Certificate103R1H8Core.padding21 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host21 = -16865997037977600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host21).trans Erdos23Certificate103R1H8Core.value21_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host21 = 250827374592000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host21).trans Erdos23Certificate103R1H8Core.value21_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host21 = 7016342860800000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host21).trans Erdos23Certificate103R1H8Core.value21_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host21 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host21).trans Erdos23Certificate103R1H8Core.value21_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host21 = -1408598387712000000000000 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host21).trans Erdos23Certificate103R1H8Core.value21_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host21 = -9161908205652479659680000 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host21).trans Erdos23Certificate103R1H8Core.value21_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host21 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host21).trans Erdos23Certificate103R1H8Core.value21_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host21 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host21).trans Erdos23Certificate103R1H8Core.value21_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host21 = -26793352896806725414675200 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host21).trans Erdos23Certificate103R1H8Core.value21_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host21 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host21).trans Erdos23Certificate103R1H8Core.value21_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host21 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host21).trans Erdos23Certificate103R1H8Core.value21_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host21 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host21).trans Erdos23Certificate103R1H8Core.value21_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host21 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host21).trans Erdos23Certificate103R1H8Core.value21_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host21 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host21).trans Erdos23Certificate103R1H8Core.value21_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host21 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host21).trans Erdos23Certificate103R1H8Core.value21_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host21 = 39248853286996026255283200 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host21).trans Erdos23Certificate103R1H8Core.value21_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host21 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host21).trans Erdos23Certificate103R1H8Core.value21_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host21 = 1484526586374358082519040 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host21).trans Erdos23Certificate103R1H8Core.value21_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host21 = 4328760199385617473657600 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host21).trans Erdos23Certificate103R1H8Core.value21_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host21 = 1842505117907783907957120 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host21).trans Erdos23Certificate103R1H8Core.value21_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host21 = -58041102093019354938240 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host21).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked22 : score (matrix 8 0x1020461) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host22 = matrix 8 0x1020461 :=
    padded_eq 0x1020461 Erdos23Certificate103R1H8Core.padding22 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host22 = -20577437885491200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host22).trans Erdos23Certificate103R1H8Core.value22_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host22 = 873495330816000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host22).trans Erdos23Certificate103R1H8Core.value22_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host22 = 3186086675904000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host22).trans Erdos23Certificate103R1H8Core.value22_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host22 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host22).trans Erdos23Certificate103R1H8Core.value22_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host22 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host22).trans Erdos23Certificate103R1H8Core.value22_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host22 = 8348992188018880221964800 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host22).trans Erdos23Certificate103R1H8Core.value22_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host22 = -19226776687040060765164800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host22).trans Erdos23Certificate103R1H8Core.value22_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host22 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host22).trans Erdos23Certificate103R1H8Core.value22_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host22 = -36011202686061694218057600 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host22).trans Erdos23Certificate103R1H8Core.value22_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host22 = 43569493154963830453939200 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host22).trans Erdos23Certificate103R1H8Core.value22_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host22 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host22).trans Erdos23Certificate103R1H8Core.value22_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host22 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host22).trans Erdos23Certificate103R1H8Core.value22_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host22 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host22).trans Erdos23Certificate103R1H8Core.value22_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host22 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host22).trans Erdos23Certificate103R1H8Core.value22_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host22 = -4589517793257967785048000 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host22).trans Erdos23Certificate103R1H8Core.value22_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host22 = 22904793426821555162419200 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host22).trans Erdos23Certificate103R1H8Core.value22_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host22 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host22).trans Erdos23Certificate103R1H8Core.value22_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host22 = -170087230966664447631360 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host22).trans Erdos23Certificate103R1H8Core.value22_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host22 = -191154788814099871080000 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host22).trans Erdos23Certificate103R1H8Core.value22_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host22 = 1550542473240230607168960 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host22).trans Erdos23Certificate103R1H8Core.value22_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host22 = -332773821867190641489600 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host22).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked23 : score (matrix 8 0x861) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host23 = matrix 8 0x861 :=
    padded_eq 0x861 Erdos23Certificate103R1H8Core.padding23 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host23 = -36437709707827200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host23).trans Erdos23Certificate103R1H8Core.value23_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host23 = 2275048292352000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host23).trans Erdos23Certificate103R1H8Core.value23_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host23 = -159250142208000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host23).trans Erdos23Certificate103R1H8Core.value23_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host23 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host23).trans Erdos23Certificate103R1H8Core.value23_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host23 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host23).trans Erdos23Certificate103R1H8Core.value23_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host23 = -5348004209131775495616000 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host23).trans Erdos23Certificate103R1H8Core.value23_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host23 = -7561866529676223244051200 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host23).trans Erdos23Certificate103R1H8Core.value23_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host23 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host23).trans Erdos23Certificate103R1H8Core.value23_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host23 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host23).trans Erdos23Certificate103R1H8Core.value23_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host23 = 15590899917074072057241600 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host23).trans Erdos23Certificate103R1H8Core.value23_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host23 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host23).trans Erdos23Certificate103R1H8Core.value23_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host23 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host23).trans Erdos23Certificate103R1H8Core.value23_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host23 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host23).trans Erdos23Certificate103R1H8Core.value23_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host23 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host23).trans Erdos23Certificate103R1H8Core.value23_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host23 = 2792898305975095630972800 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host23).trans Erdos23Certificate103R1H8Core.value23_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host23 = 25812127572075013618368000 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host23).trans Erdos23Certificate103R1H8Core.value23_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host23 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host23).trans Erdos23Certificate103R1H8Core.value23_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host23 = -342388503451359717580800 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host23).trans Erdos23Certificate103R1H8Core.value23_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host23 = -26482911031639278288000 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host23).trans Erdos23Certificate103R1H8Core.value23_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host23 = 3346495561891374344622720 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host23).trans Erdos23Certificate103R1H8Core.value23_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host23 = -58232353958642084330880 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host23).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked24 : score (matrix 8 0x20861) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host24 = matrix 8 0x20861 :=
    padded_eq 0x20861 Erdos23Certificate103R1H8Core.padding24 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host24 = -30444883066828800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host24).trans Erdos23Certificate103R1H8Core.value24_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host24 = 1005509738496000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host24).trans Erdos23Certificate103R1H8Core.value24_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host24 = 1090293355200000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host24).trans Erdos23Certificate103R1H8Core.value24_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host24 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host24).trans Erdos23Certificate103R1H8Core.value24_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host24 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host24).trans Erdos23Certificate103R1H8Core.value24_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host24 = 1578565385317737253555200 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host24).trans Erdos23Certificate103R1H8Core.value24_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host24 = 29359028419192206955180800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host24).trans Erdos23Certificate103R1H8Core.value24_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host24 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host24).trans Erdos23Certificate103R1H8Core.value24_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host24 = -122028286632900309590400 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host24).trans Erdos23Certificate103R1H8Core.value24_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host24 = 22882673161414453697971200 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host24).trans Erdos23Certificate103R1H8Core.value24_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host24 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host24).trans Erdos23Certificate103R1H8Core.value24_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host24 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host24).trans Erdos23Certificate103R1H8Core.value24_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host24 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host24).trans Erdos23Certificate103R1H8Core.value24_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host24 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host24).trans Erdos23Certificate103R1H8Core.value24_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host24 = -2013218373659531050747200 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host24).trans Erdos23Certificate103R1H8Core.value24_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host24 = -25574888000095902996076800 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host24).trans Erdos23Certificate103R1H8Core.value24_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host24 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host24).trans Erdos23Certificate103R1H8Core.value24_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host24 = -97181447240330859479040 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host24).trans Erdos23Certificate103R1H8Core.value24_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host24 = 163479548226512759299200 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host24).trans Erdos23Certificate103R1H8Core.value24_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host24 = 2114497869984757527948480 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host24).trans Erdos23Certificate103R1H8Core.value24_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host24 = -58151696625797021938560 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host24).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked25 : score (matrix 8 0x1020861) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host25 = matrix 8 0x1020861 :=
    padded_eq 0x1020861 Erdos23Certificate103R1H8Core.padding25 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host25 = -24288878733004800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host25).trans Erdos23Certificate103R1H8Core.value25_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host25 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host25).trans Erdos23Certificate103R1H8Core.value25_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host25 = 1480996019328000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host25).trans Erdos23Certificate103R1H8Core.value25_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host25 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host25).trans Erdos23Certificate103R1H8Core.value25_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host25 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host25).trans Erdos23Certificate103R1H8Core.value25_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host25 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host25).trans Erdos23Certificate103R1H8Core.value25_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host25 = -38834353158527953891929600 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host25).trans Erdos23Certificate103R1H8Core.value25_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host25 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host25).trans Erdos23Certificate103R1H8Core.value25_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host25 = -2519978704320652478553600 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host25).trans Erdos23Certificate103R1H8Core.value25_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host25 = 102675777201184849438003200 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host25).trans Erdos23Certificate103R1H8Core.value25_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host25 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host25).trans Erdos23Certificate103R1H8Core.value25_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host25 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host25).trans Erdos23Certificate103R1H8Core.value25_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host25 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host25).trans Erdos23Certificate103R1H8Core.value25_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host25 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host25).trans Erdos23Certificate103R1H8Core.value25_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host25 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host25).trans Erdos23Certificate103R1H8Core.value25_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host25 = -39853484070902172632908800 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host25).trans Erdos23Certificate103R1H8Core.value25_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host25 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host25).trans Erdos23Certificate103R1H8Core.value25_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host25 = 13284249108184933908480 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host25).trans Erdos23Certificate103R1H8Core.value25_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host25 = -496591665241616311852800 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host25).trans Erdos23Certificate103R1H8Core.value25_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host25 = 1765000356156281422548480 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host25).trans Erdos23Certificate103R1H8Core.value25_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host25 = -58228506219879520784640 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host25).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked26 : score (matrix 8 0x2020861) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host26 = matrix 8 0x2020861 :=
    padded_eq 0x2020861 Erdos23Certificate103R1H8Core.padding26 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host26 = -26912901883161600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host26).trans Erdos23Certificate103R1H8Core.value26_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host26 = 415845384192000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host26).trans Erdos23Certificate103R1H8Core.value26_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host26 = -608109698400000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host26).trans Erdos23Certificate103R1H8Core.value26_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host26 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host26).trans Erdos23Certificate103R1H8Core.value26_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host26 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host26).trans Erdos23Certificate103R1H8Core.value26_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host26 = -653480621947655875584000 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host26).trans Erdos23Certificate103R1H8Core.value26_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host26 = 8137707603823301420275200 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host26).trans Erdos23Certificate103R1H8Core.value26_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host26 = 6457630353584509503475200 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host26).trans Erdos23Certificate103R1H8Core.value26_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host26 = 31095454385502610905830400 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host26).trans Erdos23Certificate103R1H8Core.value26_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host26 = -2406821448737204170329600 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host26).trans Erdos23Certificate103R1H8Core.value26_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host26 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host26).trans Erdos23Certificate103R1H8Core.value26_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host26 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host26).trans Erdos23Certificate103R1H8Core.value26_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host26 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host26).trans Erdos23Certificate103R1H8Core.value26_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host26 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host26).trans Erdos23Certificate103R1H8Core.value26_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host26 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host26).trans Erdos23Certificate103R1H8Core.value26_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host26 = -12559203817421730131880000 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host26).trans Erdos23Certificate103R1H8Core.value26_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host26 = -4872326406380613078873600 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host26).trans Erdos23Certificate103R1H8Core.value26_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host26 = 212356503110781533306880 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host26).trans Erdos23Certificate103R1H8Core.value26_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host26 = 56688585142939121419200 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host26).trans Erdos23Certificate103R1H8Core.value26_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host26 = 404816594688655955245440 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host26).trans Erdos23Certificate103R1H8Core.value26_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host26 = -1232344466004004817114880 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host26).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked27 : score (matrix 8 0x80861) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host27 = matrix 8 0x80861 :=
    padded_eq 0x80861 Erdos23Certificate103R1H8Core.padding27 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host27 = -31561751155737600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host27).trans Erdos23Certificate103R1H8Core.value27_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host27 = 919700373504000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host27).trans Erdos23Certificate103R1H8Core.value27_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host27 = -508010278368000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host27).trans Erdos23Certificate103R1H8Core.value27_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host27 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host27).trans Erdos23Certificate103R1H8Core.value27_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host27 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host27).trans Erdos23Certificate103R1H8Core.value27_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host27 = -2808507729374491652467200 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host27).trans Erdos23Certificate103R1H8Core.value27_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host27 = 6288592351894142009817600 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host27).trans Erdos23Certificate103R1H8Core.value27_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host27 = 7890214823507531071411200 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host27).trans Erdos23Certificate103R1H8Core.value27_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host27 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host27).trans Erdos23Certificate103R1H8Core.value27_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host27 = -7486341554249074633132800 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host27).trans Erdos23Certificate103R1H8Core.value27_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host27 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host27).trans Erdos23Certificate103R1H8Core.value27_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host27 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host27).trans Erdos23Certificate103R1H8Core.value27_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host27 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host27).trans Erdos23Certificate103R1H8Core.value27_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host27 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host27).trans Erdos23Certificate103R1H8Core.value27_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host27 = 41356242974467832870400 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host27).trans Erdos23Certificate103R1H8Core.value27_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host27 = 21648994576639010994268800 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host27).trans Erdos23Certificate103R1H8Core.value27_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host27 = 2492283159513219337651200 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host27).trans Erdos23Certificate103R1H8Core.value27_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host27 = 377585178082694556057600 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host27).trans Erdos23Certificate103R1H8Core.value27_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host27 = 1030030766485493751158400 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host27).trans Erdos23Certificate103R1H8Core.value27_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host27 = 1617518457341081036079360 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host27).trans Erdos23Certificate103R1H8Core.value27_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host27 = -58334787787525696285440 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host27).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked28 : score (matrix 8 0x4080861) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host28 = matrix 8 0x4080861 :=
    padded_eq 0x4080861 Erdos23Certificate103R1H8Core.padding28 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host28 = -26486226942566400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host28).trans Erdos23Certificate103R1H8Core.value28_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host28 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host28).trans Erdos23Certificate103R1H8Core.value28_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host28 = -1096458241728000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host28).trans Erdos23Certificate103R1H8Core.value28_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host28 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host28).trans Erdos23Certificate103R1H8Core.value28_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host28 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host28).trans Erdos23Certificate103R1H8Core.value28_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host28 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host28).trans Erdos23Certificate103R1H8Core.value28_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host28 = -37181611871794029996172800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host28).trans Erdos23Certificate103R1H8Core.value28_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host28 = -4136998182208776571161600 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host28).trans Erdos23Certificate103R1H8Core.value28_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host28 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host28).trans Erdos23Certificate103R1H8Core.value28_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host28 = 5414472254527697502720000 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host28).trans Erdos23Certificate103R1H8Core.value28_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host28 = 15494709626207076160627200 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host28).trans Erdos23Certificate103R1H8Core.value28_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host28 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host28).trans Erdos23Certificate103R1H8Core.value28_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host28 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host28).trans Erdos23Certificate103R1H8Core.value28_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host28 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host28).trans Erdos23Certificate103R1H8Core.value28_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host28 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host28).trans Erdos23Certificate103R1H8Core.value28_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host28 = -29623447075285801730419200 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host28).trans Erdos23Certificate103R1H8Core.value28_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host28 = 11997228622052823152640000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host28).trans Erdos23Certificate103R1H8Core.value28_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host28 = -33210622770462334771200 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host28).trans Erdos23Certificate103R1H8Core.value28_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host28 = 297778855379512486824000 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host28).trans Erdos23Certificate103R1H8Core.value28_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host28 = 776078234379388757752320 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host28).trans Erdos23Certificate103R1H8Core.value28_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host28 = -64577685343806972571961280 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host28).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked29 : score (matrix 8 0x1061) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host29 = matrix 8 0x1061 :=
    padded_eq 0x1061 Erdos23Certificate103R1H8Core.padding29 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host29 = -36401321739571200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host29).trans Erdos23Certificate103R1H8Core.value29_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host29 = 2534676627456000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host29).trans Erdos23Certificate103R1H8Core.value29_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host29 = 239905189632000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host29).trans Erdos23Certificate103R1H8Core.value29_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host29 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host29).trans Erdos23Certificate103R1H8Core.value29_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host29 = -688371781440000000000000 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host29).trans Erdos23Certificate103R1H8Core.value29_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host29 = 12303216314871322052160000 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host29).trans Erdos23Certificate103R1H8Core.value29_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host29 = 4665436220798524911283200 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host29).trans Erdos23Certificate103R1H8Core.value29_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host29 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host29).trans Erdos23Certificate103R1H8Core.value29_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host29 = 1882852288500452147020800 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host29).trans Erdos23Certificate103R1H8Core.value29_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host29 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host29).trans Erdos23Certificate103R1H8Core.value29_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host29 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host29).trans Erdos23Certificate103R1H8Core.value29_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host29 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host29).trans Erdos23Certificate103R1H8Core.value29_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host29 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host29).trans Erdos23Certificate103R1H8Core.value29_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host29 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host29).trans Erdos23Certificate103R1H8Core.value29_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host29 = -2526057704593677898406400 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host29).trans Erdos23Certificate103R1H8Core.value29_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host29 = 14296683917285900321702400 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host29).trans Erdos23Certificate103R1H8Core.value29_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host29 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host29).trans Erdos23Certificate103R1H8Core.value29_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host29 = 235639140694342552780800 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host29).trans Erdos23Certificate103R1H8Core.value29_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host29 = 3399285564512775744336000 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host29).trans Erdos23Certificate103R1H8Core.value29_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host29 = 0 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host29).trans Erdos23Certificate103R1H8Core.value29_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host29 = -58055961853560169123200 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host29).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checkedWindow15 (i : Fin 15) :
    score (matrix 8 (FlagHosts8.masks8[15 + i.val]?.getD 0)) < 0 := by
  fin_cases i
  · exact checked15
  · exact checked16
  · exact checked17
  · exact checked18
  · exact checked19
  · exact checked20
  · exact checked21
  · exact checked22
  · exact checked23
  · exact checked24
  · exact checked25
  · exact checked26
  · exact checked27
  · exact checked28
  · exact checked29
end Erdos23Certificate103R1H8
