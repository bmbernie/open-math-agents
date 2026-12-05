import Erdos23Certificate103R1H8CoreBridge
import Erdos23Certificate103R1H8CoreHost30
import Erdos23Certificate103R1H8CoreHost31
import Erdos23Certificate103R1H8CoreHost32
import Erdos23Certificate103R1H8CoreHost33
import Erdos23Certificate103R1H8CoreHost34
import Erdos23Certificate103R1H8CoreHost35
import Erdos23Certificate103R1H8CoreHost36
import Erdos23Certificate103R1H8CoreHost37
import Erdos23Certificate103R1H8CoreHost38
import Erdos23Certificate103R1H8CoreHost39
import Erdos23Certificate103R1H8CoreHost40
import Erdos23Certificate103R1H8CoreHost41
import Erdos23Certificate103R1H8CoreHost42
import Erdos23Certificate103R1H8CoreHost43
import Erdos23Certificate103R1H8CoreHost44

namespace Erdos23Certificate103R1H8
open Erdos23Enumeration
set_option maxHeartbeats 400000
set_option maxRecDepth 12000

theorem checked30 : score (matrix 8 0x3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host30 = matrix 8 0x3 :=
    padded_eq 0x3 Erdos23Certificate103R1H8Core.padding30 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host30 = -34382577745152000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host30).trans Erdos23Certificate103R1H8Core.value30_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host30 = 10899989594112000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host30).trans Erdos23Certificate103R1H8Core.value30_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host30 = 0 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host30).trans Erdos23Certificate103R1H8Core.value30_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host30 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host30).trans Erdos23Certificate103R1H8Core.value30_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host30 = 11616187163136000000000000 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host30).trans Erdos23Certificate103R1H8Core.value30_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host30 = 6879874645083284069184000 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host30).trans Erdos23Certificate103R1H8Core.value30_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host30 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host30).trans Erdos23Certificate103R1H8Core.value30_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host30 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host30).trans Erdos23Certificate103R1H8Core.value30_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host30 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host30).trans Erdos23Certificate103R1H8Core.value30_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host30 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host30).trans Erdos23Certificate103R1H8Core.value30_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host30 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host30).trans Erdos23Certificate103R1H8Core.value30_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host30 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host30).trans Erdos23Certificate103R1H8Core.value30_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host30 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host30).trans Erdos23Certificate103R1H8Core.value30_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host30 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host30).trans Erdos23Certificate103R1H8Core.value30_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host30 = -1267591732036533910368000 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host30).trans Erdos23Certificate103R1H8Core.value30_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host30 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host30).trans Erdos23Certificate103R1H8Core.value30_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host30 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host30).trans Erdos23Certificate103R1H8Core.value30_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host30 = 235639140694342552780800 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host30).trans Erdos23Certificate103R1H8Core.value30_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host30 = 5960335047039178824960000 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host30).trans Erdos23Certificate103R1H8Core.value30_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host30 = 0 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host30).trans Erdos23Certificate103R1H8Core.value30_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host30 = -58143887123728463443200 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host30).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked31 : score (matrix 8 0xb) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host31 = matrix 8 0xb :=
    padded_eq 0xb Erdos23Certificate103R1H8Core.padding31 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host31 = -31043944021248000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host31).trans Erdos23Certificate103R1H8Core.value31_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host31 = 5320180629504000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host31).trans Erdos23Certificate103R1H8Core.value31_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host31 = 0 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host31).trans Erdos23Certificate103R1H8Core.value31_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host31 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host31).trans Erdos23Certificate103R1H8Core.value31_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host31 = 475398046656000000000000 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host31).trans Erdos23Certificate103R1H8Core.value31_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host31 = 4712830658291143967385600 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host31).trans Erdos23Certificate103R1H8Core.value31_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host31 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host31).trans Erdos23Certificate103R1H8Core.value31_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host31 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host31).trans Erdos23Certificate103R1H8Core.value31_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host31 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host31).trans Erdos23Certificate103R1H8Core.value31_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host31 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host31).trans Erdos23Certificate103R1H8Core.value31_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host31 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host31).trans Erdos23Certificate103R1H8Core.value31_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host31 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host31).trans Erdos23Certificate103R1H8Core.value31_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host31 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host31).trans Erdos23Certificate103R1H8Core.value31_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host31 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host31).trans Erdos23Certificate103R1H8Core.value31_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host31 = 5565118685247513421804800 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host31).trans Erdos23Certificate103R1H8Core.value31_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host31 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host31).trans Erdos23Certificate103R1H8Core.value31_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host31 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host31).trans Erdos23Certificate103R1H8Core.value31_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host31 = 2969053172748716165038080 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host31).trans Erdos23Certificate103R1H8Core.value31_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host31 = 6454701523207826681673600 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host31).trans Erdos23Certificate103R1H8Core.value31_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host31 = 5488469415279183999052800 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host31).trans Erdos23Certificate103R1H8Core.value31_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host31 = -58191890313615765045120 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host31).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked32 : score (matrix 8 0x4b) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host32 = matrix 8 0x4b :=
    padded_eq 0x4b Erdos23Certificate103R1H8Core.padding32 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host32 = -20611482830899200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host32).trans Erdos23Certificate103R1H8Core.value32_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host32 = 1603975053312000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host32).trans Erdos23Certificate103R1H8Core.value32_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host32 = 881797210272000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host32).trans Erdos23Certificate103R1H8Core.value32_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host32 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host32).trans Erdos23Certificate103R1H8Core.value32_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host32 = -10281219814080000000000000 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host32).trans Erdos23Certificate103R1H8Core.value32_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host32 = 13186910763753042980678400 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host32).trans Erdos23Certificate103R1H8Core.value32_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host32 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host32).trans Erdos23Certificate103R1H8Core.value32_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host32 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host32).trans Erdos23Certificate103R1H8Core.value32_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host32 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host32).trans Erdos23Certificate103R1H8Core.value32_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host32 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host32).trans Erdos23Certificate103R1H8Core.value32_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host32 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host32).trans Erdos23Certificate103R1H8Core.value32_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host32 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host32).trans Erdos23Certificate103R1H8Core.value32_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host32 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host32).trans Erdos23Certificate103R1H8Core.value32_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host32 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host32).trans Erdos23Certificate103R1H8Core.value32_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host32 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host32).trans Erdos23Certificate103R1H8Core.value32_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host32 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host32).trans Erdos23Certificate103R1H8Core.value32_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host32 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host32).trans Erdos23Certificate103R1H8Core.value32_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host32 = 2827669688332110633369600 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host32).trans Erdos23Certificate103R1H8Core.value32_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host32 = 5580444721147197905289600 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host32).trans Erdos23Certificate103R1H8Core.value32_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host32 = 6753635066887342973418240 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host32).trans Erdos23Certificate103R1H8Core.value32_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host32 = -58270141275505507244160 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host32).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked33 : score (matrix 8 0x44b) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host33 = matrix 8 0x44b :=
    padded_eq 0x44b Erdos23Certificate103R1H8Core.padding33 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host33 = -7116450736896000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host33).trans Erdos23Certificate103R1H8Core.value33_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host33 = -1564370731008000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host33).trans Erdos23Certificate103R1H8Core.value33_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host33 = 4112084633760000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host33).trans Erdos23Certificate103R1H8Core.value33_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host33 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host33).trans Erdos23Certificate103R1H8Core.value33_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host33 = -10468344747456000000000000 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host33).trans Erdos23Certificate103R1H8Core.value33_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host33 = 9357787095208812388512000 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host33).trans Erdos23Certificate103R1H8Core.value33_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host33 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host33).trans Erdos23Certificate103R1H8Core.value33_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host33 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host33).trans Erdos23Certificate103R1H8Core.value33_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host33 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host33).trans Erdos23Certificate103R1H8Core.value33_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host33 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host33).trans Erdos23Certificate103R1H8Core.value33_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host33 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host33).trans Erdos23Certificate103R1H8Core.value33_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host33 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host33).trans Erdos23Certificate103R1H8Core.value33_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host33 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host33).trans Erdos23Certificate103R1H8Core.value33_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host33 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host33).trans Erdos23Certificate103R1H8Core.value33_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host33 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host33).trans Erdos23Certificate103R1H8Core.value33_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host33 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host33).trans Erdos23Certificate103R1H8Core.value33_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host33 = -1072966186944000000000000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host33).trans Erdos23Certificate103R1H8Core.value33_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host33 = 0 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host33).trans Erdos23Certificate103R1H8Core.value33_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host33 = 4503240376938130864320000 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host33).trans Erdos23Certificate103R1H8Core.value33_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host33 = 2190767081395358836742400 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host33).trans Erdos23Certificate103R1H8Core.value33_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host33 = -58253215001697910425600 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host33).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked34 : score (matrix 8 0x844b) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host34 = matrix 8 0x844b :=
    padded_eq 0x844b Erdos23Certificate103R1H8Core.padding34 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host34 = 6140563006464000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host34).trans Erdos23Certificate103R1H8Core.value34_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host34 = -4732716515328000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host34).trans Erdos23Certificate103R1H8Core.value34_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host34 = 11445549648480000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host34).trans Erdos23Certificate103R1H8Core.value34_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host34 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host34).trans Erdos23Certificate103R1H8Core.value34_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host34 = -10655469680832000000000000 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host34).trans Erdos23Certificate103R1H8Core.value34_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host34 = 3935113842439028216448000 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host34).trans Erdos23Certificate103R1H8Core.value34_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host34 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host34).trans Erdos23Certificate103R1H8Core.value34_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host34 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host34).trans Erdos23Certificate103R1H8Core.value34_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host34 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host34).trans Erdos23Certificate103R1H8Core.value34_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host34 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host34).trans Erdos23Certificate103R1H8Core.value34_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host34 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host34).trans Erdos23Certificate103R1H8Core.value34_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host34 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host34).trans Erdos23Certificate103R1H8Core.value34_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host34 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host34).trans Erdos23Certificate103R1H8Core.value34_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host34 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host34).trans Erdos23Certificate103R1H8Core.value34_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host34 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host34).trans Erdos23Certificate103R1H8Core.value34_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host34 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host34).trans Erdos23Certificate103R1H8Core.value34_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host34 = -6437797121664000000000000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host34).trans Erdos23Certificate103R1H8Core.value34_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host34 = 0 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host34).trans Erdos23Certificate103R1H8Core.value34_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host34 = 0 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host34).trans Erdos23Certificate103R1H8Core.value34_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host34 = 246472986145281638400000 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host34).trans Erdos23Certificate103R1H8Core.value34_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host34 = -58283834295690145152000 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host34).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked35 : score (matrix 8 0x20844b) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host35 = matrix 8 0x20844b :=
    padded_eq 0x20844b Erdos23Certificate103R1H8Core.padding35 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host35 = 16589636453376000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host35).trans Erdos23Certificate103R1H8Core.value35_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host35 = -7901062299648000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host35).trans Erdos23Certificate103R1H8Core.value35_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host35 = 24627972589920000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host35).trans Erdos23Certificate103R1H8Core.value35_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host35 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host35).trans Erdos23Certificate103R1H8Core.value35_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host35 = -10842594614208000000000000 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host35).trans Erdos23Certificate103R1H8Core.value35_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host35 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host35).trans Erdos23Certificate103R1H8Core.value35_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host35 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host35).trans Erdos23Certificate103R1H8Core.value35_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host35 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host35).trans Erdos23Certificate103R1H8Core.value35_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host35 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host35).trans Erdos23Certificate103R1H8Core.value35_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host35 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host35).trans Erdos23Certificate103R1H8Core.value35_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host35 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host35).trans Erdos23Certificate103R1H8Core.value35_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host35 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host35).trans Erdos23Certificate103R1H8Core.value35_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host35 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host35).trans Erdos23Certificate103R1H8Core.value35_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host35 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host35).trans Erdos23Certificate103R1H8Core.value35_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host35 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host35).trans Erdos23Certificate103R1H8Core.value35_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host35 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host35).trans Erdos23Certificate103R1H8Core.value35_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host35 = -22532289925824000000000000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host35).trans Erdos23Certificate103R1H8Core.value35_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host35 = 0 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host35).trans Erdos23Certificate103R1H8Core.value35_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host35 = 0 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host35).trans Erdos23Certificate103R1H8Core.value35_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host35 = 0 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host35).trans Erdos23Certificate103R1H8Core.value35_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host35 = -58337796384000000000000 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host35).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked36 : score (matrix 8 0x40844b) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host36 = matrix 8 0x40844b :=
    padded_eq 0x40844b Erdos23Certificate103R1H8Core.padding36 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host36 = 8392127700096000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host36).trans Erdos23Certificate103R1H8Core.value36_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host36 = -2268447571968000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host36).trans Erdos23Certificate103R1H8Core.value36_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host36 = 8031183346080000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host36).trans Erdos23Certificate103R1H8Core.value36_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host36 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host36).trans Erdos23Certificate103R1H8Core.value36_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host36 = -1908388054944000000000000 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host36).trans Erdos23Certificate103R1H8Core.value36_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host36 = 792295400033942250384000 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host36).trans Erdos23Certificate103R1H8Core.value36_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host36 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host36).trans Erdos23Certificate103R1H8Core.value36_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host36 = -10706609649505414567680000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host36).trans Erdos23Certificate103R1H8Core.value36_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host36 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host36).trans Erdos23Certificate103R1H8Core.value36_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host36 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host36).trans Erdos23Certificate103R1H8Core.value36_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host36 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host36).trans Erdos23Certificate103R1H8Core.value36_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host36 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host36).trans Erdos23Certificate103R1H8Core.value36_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host36 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host36).trans Erdos23Certificate103R1H8Core.value36_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host36 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host36).trans Erdos23Certificate103R1H8Core.value36_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host36 = -7092738272716319650176000 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host36).trans Erdos23Certificate103R1H8Core.value36_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host36 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host36).trans Erdos23Certificate103R1H8Core.value36_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host36 = 399162990816000000000000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host36).trans Erdos23Certificate103R1H8Core.value36_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host36 = 4809916133125689314265600 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host36).trans Erdos23Certificate103R1H8Core.value36_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host36 = 0 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host36).trans Erdos23Certificate103R1H8Core.value36_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host36 = -506808939474697851379200 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host36).trans Erdos23Certificate103R1H8Core.value36_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host36 = -58306918456800504585600 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host36).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked37 : score (matrix 8 0x1044b) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host37 = matrix 8 0x1044b :=
    padded_eq 0x1044b Erdos23Certificate103R1H8Core.padding37 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host37 = -5424884473420800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host37).trans Erdos23Certificate103R1H8Core.value37_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host37 = -1036313100288000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host37).trans Erdos23Certificate103R1H8Core.value37_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host37 = 3310450806240000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host37).trans Erdos23Certificate103R1H8Core.value37_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host37 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host37).trans Erdos23Certificate103R1H8Core.value37_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host37 = -1892794310496000000000000 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host37).trans Erdos23Certificate103R1H8Core.value37_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host37 = 2507972681924748919612800 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host37).trans Erdos23Certificate103R1H8Core.value37_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host37 = 10462974333382326884544000 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host37).trans Erdos23Certificate103R1H8Core.value37_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host37 = -4417203249123282453312000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host37).trans Erdos23Certificate103R1H8Core.value37_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host37 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host37).trans Erdos23Certificate103R1H8Core.value37_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host37 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host37).trans Erdos23Certificate103R1H8Core.value37_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host37 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host37).trans Erdos23Certificate103R1H8Core.value37_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host37 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host37).trans Erdos23Certificate103R1H8Core.value37_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host37 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host37).trans Erdos23Certificate103R1H8Core.value37_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host37 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host37).trans Erdos23Certificate103R1H8Core.value37_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host37 = -4987373598071354450736000 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host37).trans Erdos23Certificate103R1H8Core.value37_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host37 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host37).trans Erdos23Certificate103R1H8Core.value37_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host37 = -840750955776000000000000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host37).trans Erdos23Certificate103R1H8Core.value37_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host37 = 132412203092897132062080 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host37).trans Erdos23Certificate103R1H8Core.value37_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host37 = 704861274353336841945600 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host37).trans Erdos23Certificate103R1H8Core.value37_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host37 = 1422410300974520060807040 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host37).trans Erdos23Certificate103R1H8Core.value37_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host37 = -58238087207607065076480 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host37).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked38 : score (matrix 8 0x41044b) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host38 = matrix 8 0x41044b :=
    padded_eq 0x41044b Erdos23Certificate103R1H8Core.padding38 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host38 = -4807273714790400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host38).trans Erdos23Certificate103R1H8Core.value38_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host38 = -1885605789696000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host38).trans Erdos23Certificate103R1H8Core.value38_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host38 = 2508816978720000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host38).trans Erdos23Certificate103R1H8Core.value38_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host38 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host38).trans Erdos23Certificate103R1H8Core.value38_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host38 = 5145070099584000000000000 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host38).trans Erdos23Certificate103R1H8Core.value38_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host38 = 5609048912926805566771200 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host38).trans Erdos23Certificate103R1H8Core.value38_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host38 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host38).trans Erdos23Certificate103R1H8Core.value38_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host38 = -7087939989092352033408000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host38).trans Erdos23Certificate103R1H8Core.value38_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host38 = -3952387874710245774067200 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host38).trans Erdos23Certificate103R1H8Core.value38_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host38 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host38).trans Erdos23Certificate103R1H8Core.value38_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host38 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host38).trans Erdos23Certificate103R1H8Core.value38_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host38 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host38).trans Erdos23Certificate103R1H8Core.value38_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host38 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host38).trans Erdos23Certificate103R1H8Core.value38_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host38 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host38).trans Erdos23Certificate103R1H8Core.value38_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host38 = 1254534383421514421280000 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host38).trans Erdos23Certificate103R1H8Core.value38_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host38 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host38).trans Erdos23Certificate103R1H8Core.value38_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host38 = -608535724608000000000000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host38).trans Erdos23Certificate103R1H8Core.value38_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host38 = 3297721719874009131187200 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host38).trans Erdos23Certificate103R1H8Core.value38_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host38 = 3180418671827378243088000 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host38).trans Erdos23Certificate103R1H8Core.value38_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host38 = -2712182738222308543111680 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host38).trans Erdos23Certificate103R1H8Core.value38_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host38 = -58315064765598988260480 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host38).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked39 : score (matrix 8 0x81044b) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host39 = matrix 8 0x81044b :=
    padded_eq 0x81044b Erdos23Certificate103R1H8Core.padding39 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host39 = -446678716492800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host39).trans Erdos23Certificate103R1H8Core.value39_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host39 = -8800960512000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host39).trans Erdos23Certificate103R1H8Core.value39_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host39 = 2817290970432000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host39).trans Erdos23Certificate103R1H8Core.value39_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host39 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host39).trans Erdos23Certificate103R1H8Core.value39_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host39 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host39).trans Erdos23Certificate103R1H8Core.value39_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host39 = 743969860936006444646400 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host39).trans Erdos23Certificate103R1H8Core.value39_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host39 = -6614175858466982411808000 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host39).trans Erdos23Certificate103R1H8Core.value39_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host39 = 4744799838378278358912000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host39).trans Erdos23Certificate103R1H8Core.value39_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host39 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host39).trans Erdos23Certificate103R1H8Core.value39_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host39 = 12173967304486236424454400 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host39).trans Erdos23Certificate103R1H8Core.value39_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host39 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host39).trans Erdos23Certificate103R1H8Core.value39_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host39 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host39).trans Erdos23Certificate103R1H8Core.value39_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host39 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host39).trans Erdos23Certificate103R1H8Core.value39_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host39 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host39).trans Erdos23Certificate103R1H8Core.value39_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host39 = -7665056501893186048920000 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host39).trans Erdos23Certificate103R1H8Core.value39_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host39 = -4429086421799687093683200 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host39).trans Erdos23Certificate103R1H8Core.value39_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host39 = -608535724608000000000000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host39).trans Erdos23Certificate103R1H8Core.value39_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host39 = 191802882833365431805440 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host39).trans Erdos23Certificate103R1H8Core.value39_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host39 = 15753367363668043075200 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host39).trans Erdos23Certificate103R1H8Core.value39_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host39 = -973413327048122986022400 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host39).trans Erdos23Certificate103R1H8Core.value39_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host39 = -58163286391223837540160 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host39).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked40 : score (matrix 8 0x801044b) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host40 = matrix 8 0x801044b :=
    padded_eq 0x801044b Erdos23Certificate103R1H8Core.padding40 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host40 = -146660504601600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host40).trans Erdos23Certificate103R1H8Core.value40_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host40 = -389442502656000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host40).trans Erdos23Certificate103R1H8Core.value40_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host40 = 2633769879840000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host40).trans Erdos23Certificate103R1H8Core.value40_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host40 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host40).trans Erdos23Certificate103R1H8Core.value40_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host40 = -1064078829024000000000000 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host40).trans Erdos23Certificate103R1H8Core.value40_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host40 = 976818995995609572105600 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host40).trans Erdos23Certificate103R1H8Core.value40_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host40 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host40).trans Erdos23Certificate103R1H8Core.value40_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host40 = -3100990820541705660672000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host40).trans Erdos23Certificate103R1H8Core.value40_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host40 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host40).trans Erdos23Certificate103R1H8Core.value40_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host40 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host40).trans Erdos23Certificate103R1H8Core.value40_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host40 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host40).trans Erdos23Certificate103R1H8Core.value40_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host40 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host40).trans Erdos23Certificate103R1H8Core.value40_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host40 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host40).trans Erdos23Certificate103R1H8Core.value40_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host40 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host40).trans Erdos23Certificate103R1H8Core.value40_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host40 = -3493521370168245243820800 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host40).trans Erdos23Certificate103R1H8Core.value40_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host40 = -6966430311859629200985600 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host40).trans Erdos23Certificate103R1H8Core.value40_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host40 = 8073345623684797282406400 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host40).trans Erdos23Certificate103R1H8Core.value40_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host40 = -690380170147803791424000 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host40).trans Erdos23Certificate103R1H8Core.value40_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host40 = 3551508978896376946051200 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host40).trans Erdos23Certificate103R1H8Core.value40_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host40 = 557745937547479923120000 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host40).trans Erdos23Certificate103R1H8Core.value40_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host40 = -58315093034720173219200 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host40).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked41 : score (matrix 8 0x84b) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host41 = matrix 8 0x84b :=
    padded_eq 0x84b Erdos23Certificate103R1H8Core.padding41 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host41 = -19059005165760000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host41).trans Erdos23Certificate103R1H8Core.value41_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host41 = 195821371392000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host41).trans Erdos23Certificate103R1H8Core.value41_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host41 = 822416926752000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host41).trans Erdos23Certificate103R1H8Core.value41_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host41 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host41).trans Erdos23Certificate103R1H8Core.value41_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host41 = -1877200566048000000000000 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host41).trans Erdos23Certificate103R1H8Core.value41_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host41 = -2513218856537204419161600 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host41).trans Erdos23Certificate103R1H8Core.value41_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host41 = 20276837740766015265369600 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host41).trans Erdos23Certificate103R1H8Core.value41_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host41 = -1131750779841639432288000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host41).trans Erdos23Certificate103R1H8Core.value41_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host41 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host41).trans Erdos23Certificate103R1H8Core.value41_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host41 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host41).trans Erdos23Certificate103R1H8Core.value41_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host41 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host41).trans Erdos23Certificate103R1H8Core.value41_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host41 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host41).trans Erdos23Certificate103R1H8Core.value41_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host41 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host41).trans Erdos23Certificate103R1H8Core.value41_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host41 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host41).trans Erdos23Certificate103R1H8Core.value41_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host41 = -4231679664932899455729600 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host41).trans Erdos23Certificate103R1H8Core.value41_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host41 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host41).trans Erdos23Certificate103R1H8Core.value41_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host41 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host41).trans Erdos23Certificate103R1H8Core.value41_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host41 = 58435241905635025572480 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host41).trans Erdos23Certificate103R1H8Core.value41_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host41 = 1088430747565725598680000 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host41).trans Erdos23Certificate103R1H8Core.value41_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host41 = 6312752041555169192719680 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host41).trans Erdos23Certificate103R1H8Core.value41_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host41 = -58160963183198224837440 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host41).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked42 : score (matrix 8 0x1084b) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host42 = matrix 8 0x1084b :=
    padded_eq 0x1084b Erdos23Certificate103R1H8Core.padding42 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host42 = -15348056294822400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host42).trans Erdos23Certificate103R1H8Core.value42_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host42 = -1203531350016000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host42).trans Erdos23Certificate103R1H8Core.value42_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host42 = 763036643232000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host42).trans Erdos23Certificate103R1H8Core.value42_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host42 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host42).trans Erdos23Certificate103R1H8Core.value42_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host42 = 5152866971808000000000000 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host42).trans Erdos23Certificate103R1H8Core.value42_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host42 = 9902598904657777042627200 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host42).trans Erdos23Certificate103R1H8Core.value42_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host42 = 1636252991460636269011200 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host42).trans Erdos23Certificate103R1H8Core.value42_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host42 = -1734618072492969412032000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host42).trans Erdos23Certificate103R1H8Core.value42_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host42 = -6164732512081923620947200 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host42).trans Erdos23Certificate103R1H8Core.value42_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host42 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host42).trans Erdos23Certificate103R1H8Core.value42_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host42 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host42).trans Erdos23Certificate103R1H8Core.value42_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host42 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host42).trans Erdos23Certificate103R1H8Core.value42_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host42 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host42).trans Erdos23Certificate103R1H8Core.value42_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host42 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host42).trans Erdos23Certificate103R1H8Core.value42_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host42 = 1753354364411369002363200 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host42).trans Erdos23Certificate103R1H8Core.value42_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host42 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host42).trans Erdos23Certificate103R1H8Core.value42_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host42 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host42).trans Erdos23Certificate103R1H8Core.value42_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host42 = 1209078037100099211727680 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host42).trans Erdos23Certificate103R1H8Core.value42_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host42 = 460948606614227064715200 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host42).trans Erdos23Certificate103R1H8Core.value42_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host42 = 3514586604201282472279680 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host42).trans Erdos23Certificate103R1H8Core.value42_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host42 = -58215105927901970255040 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host42).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked43 : score (matrix 8 0x41084b) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host43 = matrix 8 0x41084b :=
    padded_eq 0x41084b Erdos23Certificate103R1H8Core.padding43 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host43 = -10587223546905600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host43).trans Erdos23Certificate103R1H8Core.value43_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host43 = -2257446371328000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host43).trans Erdos23Certificate103R1H8Core.value43_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host43 = 1407312719424000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host43).trans Erdos23Certificate103R1H8Core.value43_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host43 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host43).trans Erdos23Certificate103R1H8Core.value43_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host43 = 7963601546880000000000000 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host43).trans Erdos23Certificate103R1H8Core.value43_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host43 = 9100219146692891206291200 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host43).trans Erdos23Certificate103R1H8Core.value43_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host43 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host43).trans Erdos23Certificate103R1H8Core.value43_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host43 = -1554197586192215668800000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host43).trans Erdos23Certificate103R1H8Core.value43_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host43 = -8977157331239899466784000 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host43).trans Erdos23Certificate103R1H8Core.value43_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host43 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host43).trans Erdos23Certificate103R1H8Core.value43_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host43 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host43).trans Erdos23Certificate103R1H8Core.value43_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host43 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host43).trans Erdos23Certificate103R1H8Core.value43_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host43 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host43).trans Erdos23Certificate103R1H8Core.value43_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host43 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host43).trans Erdos23Certificate103R1H8Core.value43_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host43 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host43).trans Erdos23Certificate103R1H8Core.value43_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host43 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host43).trans Erdos23Certificate103R1H8Core.value43_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host43 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host43).trans Erdos23Certificate103R1H8Core.value43_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host43 = 3403776001893352659072000 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host43).trans Erdos23Certificate103R1H8Core.value43_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host43 = 3070805628040034151196800 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host43).trans Erdos23Certificate103R1H8Core.value43_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host43 = -1627889563198603427656320 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host43).trans Erdos23Certificate103R1H8Core.value43_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host43 = -58199355934040546680320 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host43).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked44 : score (matrix 8 0x81084b) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host44 = matrix 8 0x81084b :=
    padded_eq 0x81084b Erdos23Certificate103R1H8Core.padding44 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host44 = -8956526970931200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host44).trans Erdos23Certificate103R1H8Core.value44_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host44 = -378441302016000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host44).trans Erdos23Certificate103R1H8Core.value44_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host44 = 409686007968000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host44).trans Erdos23Certificate103R1H8Core.value44_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host44 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host44).trans Erdos23Certificate103R1H8Core.value44_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host44 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host44).trans Erdos23Certificate103R1H8Core.value44_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host44 = 2871987746047287174902400 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host44).trans Erdos23Certificate103R1H8Core.value44_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host44 = 18818251598927132731814400 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host44).trans Erdos23Certificate103R1H8Core.value44_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host44 = -2334753062631322290720000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host44).trans Erdos23Certificate103R1H8Core.value44_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host44 = 6179467645508651651232000 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host44).trans Erdos23Certificate103R1H8Core.value44_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host44 = 2622141227724980757696000 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host44).trans Erdos23Certificate103R1H8Core.value44_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host44 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host44).trans Erdos23Certificate103R1H8Core.value44_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host44 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host44).trans Erdos23Certificate103R1H8Core.value44_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host44 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host44).trans Erdos23Certificate103R1H8Core.value44_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host44 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host44).trans Erdos23Certificate103R1H8Core.value44_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host44 = 3871313018838445542547200 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host44).trans Erdos23Certificate103R1H8Core.value44_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host44 = -22926241284421120698556800 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host44).trans Erdos23Certificate103R1H8Core.value44_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host44 = -214606802672894447539200 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host44).trans Erdos23Certificate103R1H8Core.value44_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host44 = 274476009266222479023360 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host44).trans Erdos23Certificate103R1H8Core.value44_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host44 = -265012020951119578255680 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host44).trans Erdos23Certificate103R1H8Core.value44_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host44 = -29951341907459106918720 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host44).trans Erdos23Certificate103R1H8Core.value44_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host44 = -58209531250395784775040 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host44).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checkedWindow30 (i : Fin 15) :
    score (matrix 8 (FlagHosts8.masks8[30 + i.val]?.getD 0)) < 0 := by
  fin_cases i
  · exact checked30
  · exact checked31
  · exact checked32
  · exact checked33
  · exact checked34
  · exact checked35
  · exact checked36
  · exact checked37
  · exact checked38
  · exact checked39
  · exact checked40
  · exact checked41
  · exact checked42
  · exact checked43
  · exact checked44
end Erdos23Certificate103R1H8
