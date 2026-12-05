import Erdos23Certificate103R1H8CoreBridge
import Erdos23Certificate103R1H8Host0
import Erdos23Certificate103R1H8CoreHost1
import Erdos23Certificate103R1H8CoreHost2
import Erdos23Certificate103R1H8CoreHost3
import Erdos23Certificate103R1H8CoreHost4
import Erdos23Certificate103R1H8CoreHost5
import Erdos23Certificate103R1H8CoreHost6
import Erdos23Certificate103R1H8CoreHost7
import Erdos23Certificate103R1H8CoreHost8
import Erdos23Certificate103R1H8CoreHost9
import Erdos23Certificate103R1H8CoreHost10
import Erdos23Certificate103R1H8CoreHost11
import Erdos23Certificate103R1H8CoreHost12
import Erdos23Certificate103R1H8CoreHost13
import Erdos23Certificate103R1H8CoreHost14

namespace Erdos23Certificate103R1H8
open Erdos23Enumeration
set_option maxHeartbeats 400000
set_option maxRecDepth 12000

theorem checked1 : score (matrix 8 0x1) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host1 = matrix 8 0x1 :=
    padded_eq 0x1 Erdos23Certificate103R1H8Core.padding1 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host1 = -25865460131328000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host1).trans Erdos23Certificate103R1H8Core.value1_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host1 = 20647053361152000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host1).trans Erdos23Certificate103R1H8Core.value1_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host1 = 0 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host1).trans Erdos23Certificate103R1H8Core.value1_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host1 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host1).trans Erdos23Certificate103R1H8Core.value1_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host1 = -2083289782464000000000000 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host1).trans Erdos23Certificate103R1H8Core.value1_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host1 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host1).trans Erdos23Certificate103R1H8Core.value1_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host1 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host1).trans Erdos23Certificate103R1H8Core.value1_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host1 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host1).trans Erdos23Certificate103R1H8Core.value1_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host1 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host1).trans Erdos23Certificate103R1H8Core.value1_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host1 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host1).trans Erdos23Certificate103R1H8Core.value1_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host1 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host1).trans Erdos23Certificate103R1H8Core.value1_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host1 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host1).trans Erdos23Certificate103R1H8Core.value1_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host1 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host1).trans Erdos23Certificate103R1H8Core.value1_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host1 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host1).trans Erdos23Certificate103R1H8Core.value1_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host1 = 7243708400640000000000000 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host1).trans Erdos23Certificate103R1H8Core.value1_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host1 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host1).trans Erdos23Certificate103R1H8Core.value1_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host1 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host1).trans Erdos23Certificate103R1H8Core.value1_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host1 = 0 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host1).trans Erdos23Certificate103R1H8Core.value1_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host1 = 0 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host1).trans Erdos23Certificate103R1H8Core.value1_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host1 = 0 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host1).trans Erdos23Certificate103R1H8Core.value1_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host1 = -57988152000000000000000 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host1).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked2 : score (matrix 8 0x21) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host2 = matrix 8 0x21 :=
    padded_eq 0x21 Erdos23Certificate103R1H8Core.padding2 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host2 = -39761805378355200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host2).trans Erdos23Certificate103R1H8Core.value2_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host2 = 10341128601600000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host2).trans Erdos23Certificate103R1H8Core.value2_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host2 = -909660530304000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host2).trans Erdos23Certificate103R1H8Core.value2_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host2 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host2).trans Erdos23Certificate103R1H8Core.value2_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host2 = -1281846424320000000000000 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host2).trans Erdos23Certificate103R1H8Core.value2_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host2 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host2).trans Erdos23Certificate103R1H8Core.value2_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host2 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host2).trans Erdos23Certificate103R1H8Core.value2_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host2 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host2).trans Erdos23Certificate103R1H8Core.value2_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host2 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host2).trans Erdos23Certificate103R1H8Core.value2_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host2 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host2).trans Erdos23Certificate103R1H8Core.value2_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host2 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host2).trans Erdos23Certificate103R1H8Core.value2_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host2 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host2).trans Erdos23Certificate103R1H8Core.value2_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host2 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host2).trans Erdos23Certificate103R1H8Core.value2_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host2 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host2).trans Erdos23Certificate103R1H8Core.value2_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host2 = 20535788621669165117798400 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host2).trans Erdos23Certificate103R1H8Core.value2_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host2 = 11018279661246955271577600 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host2).trans Erdos23Certificate103R1H8Core.value2_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host2 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host2).trans Erdos23Certificate103R1H8Core.value2_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host2 = 0 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host2).trans Erdos23Certificate103R1H8Core.value2_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host2 = 0 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host2).trans Erdos23Certificate103R1H8Core.value2_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host2 = 0 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host2).trans Erdos23Certificate103R1H8Core.value2_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host2 = -58115448463079610624000 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host2).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked3 : score (matrix 8 0x4021) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host3 = matrix 8 0x4021 :=
    padded_eq 0x4021 Erdos23Certificate103R1H8Core.padding3 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host3 = -45239196935577600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host3).trans Erdos23Certificate103R1H8Core.value3_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host3 = 4382878334976000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host3).trans Erdos23Certificate103R1H8Core.value3_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host3 = -1783294900992000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host3).trans Erdos23Certificate103R1H8Core.value3_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host3 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host3).trans Erdos23Certificate103R1H8Core.value3_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host3 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host3).trans Erdos23Certificate103R1H8Core.value3_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host3 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host3).trans Erdos23Certificate103R1H8Core.value3_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host3 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host3).trans Erdos23Certificate103R1H8Core.value3_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host3 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host3).trans Erdos23Certificate103R1H8Core.value3_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host3 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host3).trans Erdos23Certificate103R1H8Core.value3_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host3 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host3).trans Erdos23Certificate103R1H8Core.value3_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host3 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host3).trans Erdos23Certificate103R1H8Core.value3_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host3 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host3).trans Erdos23Certificate103R1H8Core.value3_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host3 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host3).trans Erdos23Certificate103R1H8Core.value3_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host3 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host3).trans Erdos23Certificate103R1H8Core.value3_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host3 = -240160971638738383488000 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host3).trans Erdos23Certificate103R1H8Core.value3_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host3 = 38743084333909148889139200 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host3).trans Erdos23Certificate103R1H8Core.value3_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host3 = 4078468260096963932160000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host3).trans Erdos23Certificate103R1H8Core.value3_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host3 = 0 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host3).trans Erdos23Certificate103R1H8Core.value3_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host3 = 0 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host3).trans Erdos23Certificate103R1H8Core.value3_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host3 = 0 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host3).trans Erdos23Certificate103R1H8Core.value3_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host3 = -58221879226225562188800 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host3).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked4 : score (matrix 8 0x8004021) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host4 = matrix 8 0x8004021 :=
    padded_eq 0x8004021 Erdos23Certificate103R1H8Core.padding4 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host4 = -45847795997491200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host4).trans Erdos23Certificate103R1H8Core.value4_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host4 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host4).trans Erdos23Certificate103R1H8Core.value4_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host4 = -1675216422144000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host4).trans Erdos23Certificate103R1H8Core.value4_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host4 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host4).trans Erdos23Certificate103R1H8Core.value4_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host4 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host4).trans Erdos23Certificate103R1H8Core.value4_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host4 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host4).trans Erdos23Certificate103R1H8Core.value4_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host4 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host4).trans Erdos23Certificate103R1H8Core.value4_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host4 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host4).trans Erdos23Certificate103R1H8Core.value4_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host4 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host4).trans Erdos23Certificate103R1H8Core.value4_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host4 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host4).trans Erdos23Certificate103R1H8Core.value4_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host4 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host4).trans Erdos23Certificate103R1H8Core.value4_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host4 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host4).trans Erdos23Certificate103R1H8Core.value4_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host4 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host4).trans Erdos23Certificate103R1H8Core.value4_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host4 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host4).trans Erdos23Certificate103R1H8Core.value4_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host4 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host4).trans Erdos23Certificate103R1H8Core.value4_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host4 = -174797354631435970629427200 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host4).trans Erdos23Certificate103R1H8Core.value4_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host4 = 82785229124355855728640000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host4).trans Erdos23Certificate103R1H8Core.value4_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host4 = 0 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host4).trans Erdos23Certificate103R1H8Core.value4_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host4 = 0 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host4).trans Erdos23Certificate103R1H8Core.value4_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host4 = 0 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host4).trans Erdos23Certificate103R1H8Core.value4_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host4 = -139535137926715314900787200 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host4).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked5 : score (matrix 8 0xc021) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host5 = matrix 8 0xc021 :=
    padded_eq 0xc021 Erdos23Certificate103R1H8Core.padding5 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host5 = -41124558868531200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host5).trans Erdos23Certificate103R1H8Core.value5_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host5 = 2015419957248000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host5).trans Erdos23Certificate103R1H8Core.value5_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host5 = -1780238380416000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host5).trans Erdos23Certificate103R1H8Core.value5_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host5 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host5).trans Erdos23Certificate103R1H8Core.value5_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host5 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host5).trans Erdos23Certificate103R1H8Core.value5_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host5 = 3586962753837211913856000 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host5).trans Erdos23Certificate103R1H8Core.value5_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host5 = 70732227664871444915481600 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host5).trans Erdos23Certificate103R1H8Core.value5_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host5 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host5).trans Erdos23Certificate103R1H8Core.value5_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host5 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host5).trans Erdos23Certificate103R1H8Core.value5_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host5 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host5).trans Erdos23Certificate103R1H8Core.value5_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host5 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host5).trans Erdos23Certificate103R1H8Core.value5_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host5 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host5).trans Erdos23Certificate103R1H8Core.value5_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host5 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host5).trans Erdos23Certificate103R1H8Core.value5_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host5 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host5).trans Erdos23Certificate103R1H8Core.value5_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host5 = 474203030779130811916800 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host5).trans Erdos23Certificate103R1H8Core.value5_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host5 = -35771671471191572073369600 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host5).trans Erdos23Certificate103R1H8Core.value5_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host5 = 719786922414023233958400 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host5).trans Erdos23Certificate103R1H8Core.value5_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host5 = 94255656277737021112320 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host5).trans Erdos23Certificate103R1H8Core.value5_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host5 = 995361164999505907660800 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host5).trans Erdos23Certificate103R1H8Core.value5_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host5 = 0 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host5).trans Erdos23Certificate103R1H8Core.value5_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host5 = -58251569711718269383680 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host5).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked6 : score (matrix 8 0x20c021) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host6 = matrix 8 0x20c021 :=
    padded_eq 0x20c021 Erdos23Certificate103R1H8Core.padding6 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host6 = -30474924662016000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host6).trans Erdos23Certificate103R1H8Core.value6_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host6 = 1839400747008000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host6).trans Erdos23Certificate103R1H8Core.value6_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host6 = -1275520179456000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host6).trans Erdos23Certificate103R1H8Core.value6_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host6 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host6).trans Erdos23Certificate103R1H8Core.value6_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host6 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host6).trans Erdos23Certificate103R1H8Core.value6_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host6 = 15254899765831685669068800 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host6).trans Erdos23Certificate103R1H8Core.value6_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host6 = -48359851674676946745868800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host6).trans Erdos23Certificate103R1H8Core.value6_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host6 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host6).trans Erdos23Certificate103R1H8Core.value6_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host6 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host6).trans Erdos23Certificate103R1H8Core.value6_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host6 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host6).trans Erdos23Certificate103R1H8Core.value6_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host6 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host6).trans Erdos23Certificate103R1H8Core.value6_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host6 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host6).trans Erdos23Certificate103R1H8Core.value6_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host6 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host6).trans Erdos23Certificate103R1H8Core.value6_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host6 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host6).trans Erdos23Certificate103R1H8Core.value6_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host6 = -6986224384783641698284800 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host6).trans Erdos23Certificate103R1H8Core.value6_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host6 = 5727823398906160688755200 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host6).trans Erdos23Certificate103R1H8Core.value6_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host6 = 17781146489140308694540800 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host6).trans Erdos23Certificate103R1H8Core.value6_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host6 = 0 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host6).trans Erdos23Certificate103R1H8Core.value6_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host6 = -553002282405577903161600 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host6).trans Erdos23Certificate103R1H8Core.value6_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host6 = 1133247955680407257678080 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host6).trans Erdos23Certificate103R1H8Core.value6_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host6 = -45913004826771604037272320 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host6).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked7 : score (matrix 8 0x40c021) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host7 = matrix 8 0x40c021 :=
    padded_eq 0x40c021 Erdos23Certificate103R1H8Core.padding7 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host7 = -34840124943667200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host7).trans Erdos23Certificate103R1H8Core.value7_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host7 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host7).trans Erdos23Certificate103R1H8Core.value7_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host7 = -766285747200000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host7).trans Erdos23Certificate103R1H8Core.value7_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host7 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host7).trans Erdos23Certificate103R1H8Core.value7_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host7 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host7).trans Erdos23Certificate103R1H8Core.value7_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host7 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host7).trans Erdos23Certificate103R1H8Core.value7_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host7 = -66778551025425702307353600 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host7).trans Erdos23Certificate103R1H8Core.value7_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host7 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host7).trans Erdos23Certificate103R1H8Core.value7_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host7 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host7).trans Erdos23Certificate103R1H8Core.value7_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host7 = 68826908390692144114483200 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host7).trans Erdos23Certificate103R1H8Core.value7_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host7 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host7).trans Erdos23Certificate103R1H8Core.value7_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host7 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host7).trans Erdos23Certificate103R1H8Core.value7_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host7 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host7).trans Erdos23Certificate103R1H8Core.value7_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host7 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host7).trans Erdos23Certificate103R1H8Core.value7_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host7 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host7).trans Erdos23Certificate103R1H8Core.value7_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host7 = -49255013246010423775488000 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host7).trans Erdos23Certificate103R1H8Core.value7_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host7 = 34207180971839459465472000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host7).trans Erdos23Certificate103R1H8Core.value7_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host7 = 8856166072123289272320 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host7).trans Erdos23Certificate103R1H8Core.value7_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host7 = 275536383984150189120000 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host7).trans Erdos23Certificate103R1H8Core.value7_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host7 = 1712503022752268563703040 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host7).trans Erdos23Certificate103R1H8Core.value7_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host7 = -46608990026963180460791040 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host7).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked8 : score (matrix 8 0x80c021) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host8 = matrix 8 0x80c021 :=
    padded_eq 0x80c021 Erdos23Certificate103R1H8Core.padding8 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host8 = -36347280004915200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host8).trans Erdos23Certificate103R1H8Core.value8_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host8 = 919700373504000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host8).trans Erdos23Certificate103R1H8Core.value8_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host8 = -2302076784000000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host8).trans Erdos23Certificate103R1H8Core.value8_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host8 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host8).trans Erdos23Certificate103R1H8Core.value8_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host8 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host8).trans Erdos23Certificate103R1H8Core.value8_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host8 = -2034710933887310052787200 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host8).trans Erdos23Certificate103R1H8Core.value8_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host8 = 34816356805177060277644800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host8).trans Erdos23Certificate103R1H8Core.value8_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host8 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host8).trans Erdos23Certificate103R1H8Core.value8_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host8 = 48184326128244452147020800 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host8).trans Erdos23Certificate103R1H8Core.value8_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host8 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host8).trans Erdos23Certificate103R1H8Core.value8_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host8 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host8).trans Erdos23Certificate103R1H8Core.value8_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host8 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host8).trans Erdos23Certificate103R1H8Core.value8_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host8 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host8).trans Erdos23Certificate103R1H8Core.value8_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host8 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host8).trans Erdos23Certificate103R1H8Core.value8_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host8 = -529898882117953158796800 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host8).trans Erdos23Certificate103R1H8Core.value8_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host8 = -55396275855409702490054400 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host8).trans Erdos23Certificate103R1H8Core.value8_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host8 = 1006864029765744926054400 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host8).trans Erdos23Certificate103R1H8Core.value8_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host8 = 94255656277737021112320 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host8).trans Erdos23Certificate103R1H8Core.value8_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host8 = 710900451828921417321600 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host8).trans Erdos23Certificate103R1H8Core.value8_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host8 = 0 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host8).trans Erdos23Certificate103R1H8Core.value8_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host8 = -10877839015532249912484480 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host8).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked9 : score (matrix 8 0x61) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host9 = matrix 8 0x61 :=
    padded_eq 0x61 Erdos23Certificate103R1H8Core.padding9 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host9 = -40187964554496000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host9).trans Erdos23Certificate103R1H8Core.value9_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host9 = 5251973185536000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host9).trans Erdos23Certificate103R1H8Core.value9_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host9 = -787179364416000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host9).trans Erdos23Certificate103R1H8Core.value9_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host9 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host9).trans Erdos23Certificate103R1H8Core.value9_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host9 = -1008833387520000000000000 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host9).trans Erdos23Certificate103R1H8Core.value9_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host9 = 7123481503313099602809600 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host9).trans Erdos23Certificate103R1H8Core.value9_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host9 = 13045994797710784602412800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host9).trans Erdos23Certificate103R1H8Core.value9_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host9 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host9).trans Erdos23Certificate103R1H8Core.value9_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host9 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host9).trans Erdos23Certificate103R1H8Core.value9_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host9 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host9).trans Erdos23Certificate103R1H8Core.value9_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host9 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host9).trans Erdos23Certificate103R1H8Core.value9_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host9 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host9).trans Erdos23Certificate103R1H8Core.value9_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host9 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host9).trans Erdos23Certificate103R1H8Core.value9_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host9 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host9).trans Erdos23Certificate103R1H8Core.value9_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host9 = 14610824889941292259104000 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host9).trans Erdos23Certificate103R1H8Core.value9_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host9 = -1369806265651586870620800 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host9).trans Erdos23Certificate103R1H8Core.value9_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host9 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host9).trans Erdos23Certificate103R1H8Core.value9_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host9 = 164947398486039786946560 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host9).trans Erdos23Certificate103R1H8Core.value9_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host9 = 3098416644460039267929600 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host9).trans Erdos23Certificate103R1H8Core.value9_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host9 = 0 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host9).trans Erdos23Certificate103R1H8Core.value9_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host9 = -58145152636331351418240 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host9).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked10 : score (matrix 8 0x461) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host10 = matrix 8 0x461 :=
    padded_eq 0x461 Erdos23Certificate103R1H8Core.padding10 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host10 = -31418749992038400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host10).trans Erdos23Certificate103R1H8Core.value10_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host10 = 2924119130112000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host10).trans Erdos23Certificate103R1H8Core.value10_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host10 = 179928892224000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host10).trans Erdos23Certificate103R1H8Core.value10_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host10 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host10).trans Erdos23Certificate103R1H8Core.value10_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host10 = -1729059993792000000000000 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host10).trans Erdos23Certificate103R1H8Core.value10_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host10 = 8386072822638871024665600 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host10).trans Erdos23Certificate103R1H8Core.value10_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host10 = -17178294100045432203302400 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host10).trans Erdos23Certificate103R1H8Core.value10_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host10 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host10).trans Erdos23Certificate103R1H8Core.value10_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host10 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host10).trans Erdos23Certificate103R1H8Core.value10_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host10 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host10).trans Erdos23Certificate103R1H8Core.value10_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host10 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host10).trans Erdos23Certificate103R1H8Core.value10_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host10 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host10).trans Erdos23Certificate103R1H8Core.value10_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host10 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host10).trans Erdos23Certificate103R1H8Core.value10_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host10 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host10).trans Erdos23Certificate103R1H8Core.value10_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host10 = -545425341462137417155200 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host10).trans Erdos23Certificate103R1H8Core.value10_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host10 = 32715353258437231322064000 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host10).trans Erdos23Certificate103R1H8Core.value10_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host10 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host10).trans Erdos23Certificate103R1H8Core.value10_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host10 = 1484526586374358082519040 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host10).trans Erdos23Certificate103R1H8Core.value10_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host10 = 1812555235723215094113600 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host10).trans Erdos23Certificate103R1H8Core.value10_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host10 = 3310858685479795628365440 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host10).trans Erdos23Certificate103R1H8Core.value10_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host10 = -58114816348498468729920 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host10).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked11 : score (matrix 8 0x8461) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host11 = matrix 8 0x8461 :=
    padded_eq 0x8461 Erdos23Certificate103R1H8Core.padding11 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host11 = -16998306714777600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host11).trans Erdos23Certificate103R1H8Core.value11_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host11 = 1691984658432000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host11).trans Erdos23Certificate103R1H8Core.value11_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host11 = 2121834151008000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host11).trans Erdos23Certificate103R1H8Core.value11_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host11 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host11).trans Erdos23Certificate103R1H8Core.value11_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host11 = -1744653738240000000000000 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host11).trans Erdos23Certificate103R1H8Core.value11_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host11 = 6980595594222745672992000 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host11).trans Erdos23Certificate103R1H8Core.value11_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host11 = 16694797329994646051366400 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host11).trans Erdos23Certificate103R1H8Core.value11_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host11 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host11).trans Erdos23Certificate103R1H8Core.value11_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host11 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host11).trans Erdos23Certificate103R1H8Core.value11_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host11 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host11).trans Erdos23Certificate103R1H8Core.value11_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host11 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host11).trans Erdos23Certificate103R1H8Core.value11_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host11 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host11).trans Erdos23Certificate103R1H8Core.value11_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host11 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host11).trans Erdos23Certificate103R1H8Core.value11_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host11 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host11).trans Erdos23Certificate103R1H8Core.value11_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host11 = -1486582597447678332921600 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host11).trans Erdos23Certificate103R1H8Core.value11_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host11 = -10344270287700811265587200 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host11).trans Erdos23Certificate103R1H8Core.value11_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host11 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host11).trans Erdos23Certificate103R1H8Core.value11_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host11 = 0 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host11).trans Erdos23Certificate103R1H8Core.value11_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host11 = 1119340875948627671366400 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host11).trans Erdos23Certificate103R1H8Core.value11_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host11 = 1907164737941600369975040 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host11).trans Erdos23Certificate103R1H8Core.value11_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host11 = -58095990618469832808960 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host11).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked12 : score (matrix 8 0x208461) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host12 = matrix 8 0x208461 :=
    padded_eq 0x208461 Erdos23Certificate103R1H8Core.padding12 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host12 = 259887561984000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host12).trans Erdos23Certificate103R1H8Core.value12_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host12 = 459850186752000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host12).trans Erdos23Certificate103R1H8Core.value12_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host12 = 5189489422560000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host12).trans Erdos23Certificate103R1H8Core.value12_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host12 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host12).trans Erdos23Certificate103R1H8Core.value12_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host12 = -1760247482688000000000000 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host12).trans Erdos23Certificate103R1H8Core.value12_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host12 = 4636836662897618383392000 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host12).trans Erdos23Certificate103R1H8Core.value12_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host12 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host12).trans Erdos23Certificate103R1H8Core.value12_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host12 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host12).trans Erdos23Certificate103R1H8Core.value12_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host12 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host12).trans Erdos23Certificate103R1H8Core.value12_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host12 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host12).trans Erdos23Certificate103R1H8Core.value12_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host12 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host12).trans Erdos23Certificate103R1H8Core.value12_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host12 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host12).trans Erdos23Certificate103R1H8Core.value12_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host12 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host12).trans Erdos23Certificate103R1H8Core.value12_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host12 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host12).trans Erdos23Certificate103R1H8Core.value12_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host12 = -2633900359680000000000000 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host12).trans Erdos23Certificate103R1H8Core.value12_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host12 = -10547540141809515747840000 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host12).trans Erdos23Certificate103R1H8Core.value12_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host12 = 4602917769696000000000000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host12).trans Erdos23Certificate103R1H8Core.value12_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host12 = 0 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host12).trans Erdos23Certificate103R1H8Core.value12_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host12 = 0 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host12).trans Erdos23Certificate103R1H8Core.value12_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host12 = -265477265339470473600000 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host12).trans Erdos23Certificate103R1H8Core.value12_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host12 = -58183645627367838048000 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host12).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked13 : score (matrix 8 0x408461) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host13 = matrix 8 0x408461 :=
    padded_eq 0x408461 Erdos23Certificate103R1H8Core.padding13 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host13 = -13374725106931200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host13).trans Erdos23Certificate103R1H8Core.value13_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host13 = 915299893248000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host13).trans Erdos23Certificate103R1H8Core.value13_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host13 = 1919890450656000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host13).trans Erdos23Certificate103R1H8Core.value13_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host13 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host13).trans Erdos23Certificate103R1H8Core.value13_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host13 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host13).trans Erdos23Certificate103R1H8Core.value13_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host13 = 138522999812392125158400 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host13).trans Erdos23Certificate103R1H8Core.value13_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host13 = -4261996857173974358918400 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host13).trans Erdos23Certificate103R1H8Core.value13_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host13 = 5883798597182360567712000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host13).trans Erdos23Certificate103R1H8Core.value13_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host13 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host13).trans Erdos23Certificate103R1H8Core.value13_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host13 = 28448408621880456702739200 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host13).trans Erdos23Certificate103R1H8Core.value13_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host13 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host13).trans Erdos23Certificate103R1H8Core.value13_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host13 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host13).trans Erdos23Certificate103R1H8Core.value13_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host13 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host13).trans Erdos23Certificate103R1H8Core.value13_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host13 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host13).trans Erdos23Certificate103R1H8Core.value13_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host13 = -7761964885472891433283200 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host13).trans Erdos23Certificate103R1H8Core.value13_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host13 = -34620631634758363062566400 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host13).trans Erdos23Certificate103R1H8Core.value13_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host13 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host13).trans Erdos23Certificate103R1H8Core.value13_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host13 = -278760142236385114131840 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host13).trans Erdos23Certificate103R1H8Core.value13_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host13 = -287427549478166703446400 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host13).trans Erdos23Certificate103R1H8Core.value13_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host13 = 644966484026460786317760 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host13).trans Erdos23Certificate103R1H8Core.value13_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host13 = -22634619129245310490418880 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host13).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked14 : score (matrix 8 0x808461) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host14 = matrix 8 0x808461 :=
    padded_eq 0x808461 Erdos23Certificate103R1H8Core.padding14 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host14 = -11549413867622400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host14).trans Erdos23Certificate103R1H8Core.value14_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host14 = 666672758784000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host14).trans Erdos23Certificate103R1H8Core.value14_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host14 = 5990321032992000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host14).trans Erdos23Certificate103R1H8Core.value14_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host14 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host14).trans Erdos23Certificate103R1H8Core.value14_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host14 = -1056281956800000000000000 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host14).trans Erdos23Certificate103R1H8Core.value14_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host14 = 1241256484352721769516800 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host14).trans Erdos23Certificate103R1H8Core.value14_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host14 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host14).trans Erdos23Certificate103R1H8Core.value14_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host14 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host14).trans Erdos23Certificate103R1H8Core.value14_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host14 = 13686123372645121035148800 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host14).trans Erdos23Certificate103R1H8Core.value14_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host14 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host14).trans Erdos23Certificate103R1H8Core.value14_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host14 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host14).trans Erdos23Certificate103R1H8Core.value14_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host14 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host14).trans Erdos23Certificate103R1H8Core.value14_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host14 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host14).trans Erdos23Certificate103R1H8Core.value14_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host14 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host14).trans Erdos23Certificate103R1H8Core.value14_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host14 = -2272906277031306782073600 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host14).trans Erdos23Certificate103R1H8Core.value14_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host14 = -22422717930604279961548800 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host14).trans Erdos23Certificate103R1H8Core.value14_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host14 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host14).trans Erdos23Certificate103R1H8Core.value14_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host14 = 94255656277737021112320 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host14).trans Erdos23Certificate103R1H8Core.value14_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host14 = 4019055052724433791395200 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host14).trans Erdos23Certificate103R1H8Core.value14_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host14 = -318485146906978144151040 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host14).trans Erdos23Certificate103R1H8Core.value14_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host14 = -11922120821188951270600320 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host14).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checkedWindow0 (i : Fin 15) :
    score (matrix 8 (FlagHosts8.masks8[0 + i.val]?.getD 0)) < 0 := by
  fin_cases i
  · exact checked0
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4
  · exact checked5
  · exact checked6
  · exact checked7
  · exact checked8
  · exact checked9
  · exact checked10
  · exact checked11
  · exact checked12
  · exact checked13
  · exact checked14
end Erdos23Certificate103R1H8
