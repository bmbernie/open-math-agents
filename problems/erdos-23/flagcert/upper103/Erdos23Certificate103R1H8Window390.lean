import Erdos23Certificate103R1H8CoreBridge
import Erdos23Certificate103R1H8CoreHost390
import Erdos23Certificate103R1H8CoreHost391
import Erdos23Certificate103R1H8CoreHost392
import Erdos23Certificate103R1H8CoreHost393
import Erdos23Certificate103R1H8CoreHost394
import Erdos23Certificate103R1H8CoreHost395
import Erdos23Certificate103R1H8CoreHost396
import Erdos23Certificate103R1H8CoreHost397
import Erdos23Certificate103R1H8CoreHost398
import Erdos23Certificate103R1H8CoreHost399
import Erdos23Certificate103R1H8CoreHost400
import Erdos23Certificate103R1H8CoreHost401
import Erdos23Certificate103R1H8CoreHost402
import Erdos23Certificate103R1H8CoreHost403
import Erdos23Certificate103R1H8CoreHost404

namespace Erdos23Certificate103R1H8
open Erdos23Enumeration
set_option maxHeartbeats 400000
set_option maxRecDepth 12000

theorem checked390 : score (matrix 8 0x900e5b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host390 = matrix 8 0x900e5b3 :=
    padded_eq 0x900e5b3 Erdos23Certificate103R1H8Core.padding390 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host390 = 1101050646912000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host390).trans Erdos23Certificate103R1H8Core.value390_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host390 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host390).trans Erdos23Certificate103R1H8Core.value390_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host390 = -1267896206016000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host390).trans Erdos23Certificate103R1H8Core.value390_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host390 = -2203646002977063903241440 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host390).trans Erdos23Certificate103R1H8Core.value390_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host390 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host390).trans Erdos23Certificate103R1H8Core.value390_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host390 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host390).trans Erdos23Certificate103R1H8Core.value390_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host390 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host390).trans Erdos23Certificate103R1H8Core.value390_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host390 = -544427751226683662784000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host390).trans Erdos23Certificate103R1H8Core.value390_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host390 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host390).trans Erdos23Certificate103R1H8Core.value390_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host390 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host390).trans Erdos23Certificate103R1H8Core.value390_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host390 = -6429459526023207961152000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host390).trans Erdos23Certificate103R1H8Core.value390_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host390 = 11787219522185412245356800 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host390).trans Erdos23Certificate103R1H8Core.value390_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host390 = -471622577895779476262400 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host390).trans Erdos23Certificate103R1H8Core.value390_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host390 = -9506052671336181957916800 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host390).trans Erdos23Certificate103R1H8Core.value390_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host390 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host390).trans Erdos23Certificate103R1H8Core.value390_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host390 = -1139851268060718359462400 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host390).trans Erdos23Certificate103R1H8Core.value390_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host390 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host390).trans Erdos23Certificate103R1H8Core.value390_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host390 = 9635770131611401775919360 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host390).trans Erdos23Certificate103R1H8Core.value390_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host390 = -1359561369306578643244800 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host390).trans Erdos23Certificate103R1H8Core.value390_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host390 = 340268626238612348363520 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host390).trans Erdos23Certificate103R1H8Core.value390_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host390 = -58208445894787594424160 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host390).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked391 : score (matrix 8 0x365b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host391 = matrix 8 0x365b3 :=
    padded_eq 0x365b3 Erdos23Certificate103R1H8Core.padding391 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host391 = 9594019654963200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host391).trans Erdos23Certificate103R1H8Core.value391_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host391 = 195821371392000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host391).trans Erdos23Certificate103R1H8Core.value391_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host391 = 932270451264000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host391).trans Erdos23Certificate103R1H8Core.value391_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host391 = 5694058947738082354224000 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host391).trans Erdos23Certificate103R1H8Core.value391_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host391 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host391).trans Erdos23Certificate103R1H8Core.value391_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host391 = -460386909798808957804800 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host391).trans Erdos23Certificate103R1H8Core.value391_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host391 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host391).trans Erdos23Certificate103R1H8Core.value391_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host391 = 14105951591609256992467200 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host391).trans Erdos23Certificate103R1H8Core.value391_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host391 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host391).trans Erdos23Certificate103R1H8Core.value391_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host391 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host391).trans Erdos23Certificate103R1H8Core.value391_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host391 = -19459891703145649268332800 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host391).trans Erdos23Certificate103R1H8Core.value391_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host391 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host391).trans Erdos23Certificate103R1H8Core.value391_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host391 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host391).trans Erdos23Certificate103R1H8Core.value391_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host391 = -212070183552000000000000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host391).trans Erdos23Certificate103R1H8Core.value391_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host391 = -14449474985979822465456000 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host391).trans Erdos23Certificate103R1H8Core.value391_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host391 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host391).trans Erdos23Certificate103R1H8Core.value391_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host391 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host391).trans Erdos23Certificate103R1H8Core.value391_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host391 = 17606619677610807609600 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host391).trans Erdos23Certificate103R1H8Core.value391_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host391 = 857128450277213644492800 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host391).trans Erdos23Certificate103R1H8Core.value391_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host391 = 3126585911562516006490560 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host391).trans Erdos23Certificate103R1H8Core.value391_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host391 = -58380783992400886309440 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host391).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked392 : score (matrix 8 0x2365b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host392 = matrix 8 0x2365b3 :=
    padded_eq 0x2365b3 Erdos23Certificate103R1H8Core.padding392 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host392 = 8138657666880000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host392).trans Erdos23Certificate103R1H8Core.value392_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host392 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host392).trans Erdos23Certificate103R1H8Core.value392_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host392 = 1220264826336000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host392).trans Erdos23Certificate103R1H8Core.value392_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host392 = 2233387685276319047861760 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host392).trans Erdos23Certificate103R1H8Core.value392_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host392 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host392).trans Erdos23Certificate103R1H8Core.value392_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host392 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host392).trans Erdos23Certificate103R1H8Core.value392_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host392 = 8392842997821173209017600 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host392).trans Erdos23Certificate103R1H8Core.value392_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host392 = -815857028783375991379200 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host392).trans Erdos23Certificate103R1H8Core.value392_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host392 = 362992985424852366297600 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host392).trans Erdos23Certificate103R1H8Core.value392_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host392 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host392).trans Erdos23Certificate103R1H8Core.value392_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host392 = 6553520940325460742547200 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host392).trans Erdos23Certificate103R1H8Core.value392_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host392 = -14098531450501752718348800 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host392).trans Erdos23Certificate103R1H8Core.value392_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host392 = -6624580889585861100345600 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host392).trans Erdos23Certificate103R1H8Core.value392_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host392 = 280665670752000000000000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host392).trans Erdos23Certificate103R1H8Core.value392_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host392 = -6873480939068840415945600 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host392).trans Erdos23Certificate103R1H8Core.value392_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host392 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host392).trans Erdos23Certificate103R1H8Core.value392_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host392 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host392).trans Erdos23Certificate103R1H8Core.value392_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host392 = 1501583369725856436163200 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host392).trans Erdos23Certificate103R1H8Core.value392_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host392 = 754446690928199642803200 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host392).trans Erdos23Certificate103R1H8Core.value392_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host392 = -1084194568073866979300160 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host392).trans Erdos23Certificate103R1H8Core.value392_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host392 = -58282042543835760628800 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host392).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked393 : score (matrix 8 0x4365b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host393 = matrix 8 0x4365b3 :=
    padded_eq 0x4365b3 Erdos23Certificate103R1H8Core.padding393 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host393 = 4590388981094400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host393).trans Erdos23Certificate103R1H8Core.value393_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host393 = 151816568832000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host393).trans Erdos23Certificate103R1H8Core.value393_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host393 = -1597329626688000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host393).trans Erdos23Certificate103R1H8Core.value393_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host393 = 3539091342731938312488480 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host393).trans Erdos23Certificate103R1H8Core.value393_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host393 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host393).trans Erdos23Certificate103R1H8Core.value393_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host393 = -1451723388016270880851200 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host393).trans Erdos23Certificate103R1H8Core.value393_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host393 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host393).trans Erdos23Certificate103R1H8Core.value393_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host393 = -5044387988231407430899200 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host393).trans Erdos23Certificate103R1H8Core.value393_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host393 = -2642994516576471948748800 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host393).trans Erdos23Certificate103R1H8Core.value393_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host393 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host393).trans Erdos23Certificate103R1H8Core.value393_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host393 = -11279720059702160471424000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host393).trans Erdos23Certificate103R1H8Core.value393_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host393 = 20925529092072382837248000 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host393).trans Erdos23Certificate103R1H8Core.value393_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host393 = -6308012342203182974678400 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host393).trans Erdos23Certificate103R1H8Core.value393_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host393 = 322232691207325239417600 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host393).trans Erdos23Certificate103R1H8Core.value393_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host393 = -391076883101349391190400 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host393).trans Erdos23Certificate103R1H8Core.value393_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host393 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host393).trans Erdos23Certificate103R1H8Core.value393_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host393 = -740519565696000000000000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host393).trans Erdos23Certificate103R1H8Core.value393_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host393 = 705701401176921804334080 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host393).trans Erdos23Certificate103R1H8Core.value393_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host393 = -78605604744814101888000 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host393).trans Erdos23Certificate103R1H8Core.value393_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host393 = -758578313815229933876160 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host393).trans Erdos23Certificate103R1H8Core.value393_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host393 = -58188211659918940068000 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host393).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked394 : score (matrix 8 0xc365b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host394 = matrix 8 0xc365b3 :=
    padded_eq 0xc365b3 Erdos23Certificate103R1H8Core.padding394 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host394 = 280975765708800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host394).trans Erdos23Certificate103R1H8Core.value394_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host394 = 107811766272000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host394).trans Erdos23Certificate103R1H8Core.value394_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host394 = -4601971972800000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host394).trans Erdos23Certificate103R1H8Core.value394_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host394 = -2672622673005483057844320 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host394).trans Erdos23Certificate103R1H8Core.value394_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host394 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host394).trans Erdos23Certificate103R1H8Core.value394_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host394 = -144474084148776917875200 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host394).trans Erdos23Certificate103R1H8Core.value394_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host394 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host394).trans Erdos23Certificate103R1H8Core.value394_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host394 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host394).trans Erdos23Certificate103R1H8Core.value394_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host394 = -6168059442352394002137600 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host394).trans Erdos23Certificate103R1H8Core.value394_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host394 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host394).trans Erdos23Certificate103R1H8Core.value394_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host394 = -7643094818688000000000000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host394).trans Erdos23Certificate103R1H8Core.value394_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host394 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host394).trans Erdos23Certificate103R1H8Core.value394_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host394 = -1744189570314905982912000 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host394).trans Erdos23Certificate103R1H8Core.value394_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host394 = -109464372288000000000000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host394).trans Erdos23Certificate103R1H8Core.value394_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host394 = 23765755057532336804486400 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host394).trans Erdos23Certificate103R1H8Core.value394_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host394 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host394).trans Erdos23Certificate103R1H8Core.value394_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host394 = -1414549807142400000000000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host394).trans Erdos23Certificate103R1H8Core.value394_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host394 = -1000162254357768463764480 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host394).trans Erdos23Certificate103R1H8Core.value394_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host394 = 1786280489785201329100800 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host394).trans Erdos23Certificate103R1H8Core.value394_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host394 = -500367890272993313504640 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host394).trans Erdos23Certificate103R1H8Core.value394_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host394 = -58133806072383604451040 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host394).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked395 : score (matrix 8 0x12365b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host395 = matrix 8 0x12365b3 :=
    padded_eq 0x12365b3 Erdos23Certificate103R1H8Core.padding395 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host395 = 4870643458406400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host395).trans Erdos23Certificate103R1H8Core.value395_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host395 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host395).trans Erdos23Certificate103R1H8Core.value395_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host395 = 1389498634368000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host395).trans Erdos23Certificate103R1H8Core.value395_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host395 = -3785509102416275180768640 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host395).trans Erdos23Certificate103R1H8Core.value395_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host395 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host395).trans Erdos23Certificate103R1H8Core.value395_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host395 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host395).trans Erdos23Certificate103R1H8Core.value395_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host395 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host395).trans Erdos23Certificate103R1H8Core.value395_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host395 = 14979039376785364241856000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host395).trans Erdos23Certificate103R1H8Core.value395_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host395 = 1194979720062287580134400 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host395).trans Erdos23Certificate103R1H8Core.value395_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host395 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host395).trans Erdos23Certificate103R1H8Core.value395_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host395 = 1835934315264000000000000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host395).trans Erdos23Certificate103R1H8Core.value395_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host395 = -19703313411451272919756800 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host395).trans Erdos23Certificate103R1H8Core.value395_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host395 = -7502499433514039799398400 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host395).trans Erdos23Certificate103R1H8Core.value395_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host395 = 1546803050112000000000000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host395).trans Erdos23Certificate103R1H8Core.value395_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host395 = 2627733624960090922272000 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host395).trans Erdos23Certificate103R1H8Core.value395_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host395 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host395).trans Erdos23Certificate103R1H8Core.value395_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host395 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host395).trans Erdos23Certificate103R1H8Core.value395_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host395 = -2734905198385056727534080 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host395).trans Erdos23Certificate103R1H8Core.value395_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host395 = 2401743787319107676736000 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host395).trans Erdos23Certificate103R1H8Core.value395_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host395 = 2821569766007950832799360 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host395).trans Erdos23Certificate103R1H8Core.value395_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host395 = -58281412481443373660160 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host395).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked396 : score (matrix 8 0x40365b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host396 = matrix 8 0x40365b3 :=
    padded_eq 0x40365b3 Erdos23Certificate103R1H8Core.padding396 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host396 = 673589749824000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host396).trans Erdos23Certificate103R1H8Core.value396_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host396 = 151816568832000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host396).trans Erdos23Certificate103R1H8Core.value396_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host396 = -603766400544000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host396).trans Erdos23Certificate103R1H8Core.value396_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host396 = -171118745009470249876800 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host396).trans Erdos23Certificate103R1H8Core.value396_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host396 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host396).trans Erdos23Certificate103R1H8Core.value396_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host396 = -801646205009943909888000 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host396).trans Erdos23Certificate103R1H8Core.value396_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host396 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host396).trans Erdos23Certificate103R1H8Core.value396_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host396 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host396).trans Erdos23Certificate103R1H8Core.value396_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host396 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host396).trans Erdos23Certificate103R1H8Core.value396_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host396 = -660223207304589858566400 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host396).trans Erdos23Certificate103R1H8Core.value396_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host396 = 4646611549550991477628800 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host396).trans Erdos23Certificate103R1H8Core.value396_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host396 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host396).trans Erdos23Certificate103R1H8Core.value396_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host396 = 8596177850144159022960000 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host396).trans Erdos23Certificate103R1H8Core.value396_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host396 = -825322728384000000000000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host396).trans Erdos23Certificate103R1H8Core.value396_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host396 = -11378478200671375348665600 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host396).trans Erdos23Certificate103R1H8Core.value396_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host396 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host396).trans Erdos23Certificate103R1H8Core.value396_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host396 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host396).trans Erdos23Certificate103R1H8Core.value396_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host396 = 361029343424458964808960 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host396).trans Erdos23Certificate103R1H8Core.value396_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host396 = 172665922504081861690560 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host396).trans Erdos23Certificate103R1H8Core.value396_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host396 = -219475063703538871925760 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host396).trans Erdos23Certificate103R1H8Core.value396_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host396 = -58139566347226911834240 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host396).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked397 : score (matrix 8 0x44365b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host397 = matrix 8 0x44365b3 :=
    padded_eq 0x44365b3 Erdos23Certificate103R1H8Core.padding397 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host397 = -2951743011840000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host397).trans Erdos23Certificate103R1H8Core.value397_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host397 = 107811766272000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host397).trans Erdos23Certificate103R1H8Core.value397_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host397 = -3625166308896000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host397).trans Erdos23Certificate103R1H8Core.value397_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host397 = -5966190125958560787392640 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host397).trans Erdos23Certificate103R1H8Core.value397_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host397 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host397).trans Erdos23Certificate103R1H8Core.value397_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host397 = -1259634650470487029497600 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host397).trans Erdos23Certificate103R1H8Core.value397_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host397 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host397).trans Erdos23Certificate103R1H8Core.value397_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host397 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host397).trans Erdos23Certificate103R1H8Core.value397_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host397 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host397).trans Erdos23Certificate103R1H8Core.value397_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host397 = -493908717312000000000000 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host397).trans Erdos23Certificate103R1H8Core.value397_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host397 = -14368222479744000000000000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host397).trans Erdos23Certificate103R1H8Core.value397_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host397 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host397).trans Erdos23Certificate103R1H8Core.value397_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host397 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host397).trans Erdos23Certificate103R1H8Core.value397_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host397 = -582039707249349521164800 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host397).trans Erdos23Certificate103R1H8Core.value397_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host397 = 27052342515018533393452800 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host397).trans Erdos23Certificate103R1H8Core.value397_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host397 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host397).trans Erdos23Certificate103R1H8Core.value397_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host397 = -807008889945600000000000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host397).trans Erdos23Certificate103R1H8Core.value397_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host397 = 669051547749210689164800 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host397).trans Erdos23Certificate103R1H8Core.value397_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host397 = 35013951233546760125280 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host397).trans Erdos23Certificate103R1H8Core.value397_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host397 = 2131631279378246813629440 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host397).trans Erdos23Certificate103R1H8Core.value397_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host397 = -58062831764459681682720 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host397).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked398 : score (matrix 8 0x80365b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host398 = matrix 8 0x80365b3 :=
    padded_eq 0x80365b3 Erdos23Certificate103R1H8Core.padding398 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host398 = 4578743899699200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host398).trans Erdos23Certificate103R1H8Core.value398_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host398 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host398).trans Erdos23Certificate103R1H8Core.value398_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host398 = -258431386176000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host398).trans Erdos23Certificate103R1H8Core.value398_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host398 = -2492969236026189295874880 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host398).trans Erdos23Certificate103R1H8Core.value398_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host398 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host398).trans Erdos23Certificate103R1H8Core.value398_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host398 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host398).trans Erdos23Certificate103R1H8Core.value398_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host398 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host398).trans Erdos23Certificate103R1H8Core.value398_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host398 = -1194812466264186650784000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host398).trans Erdos23Certificate103R1H8Core.value398_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host398 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host398).trans Erdos23Certificate103R1H8Core.value398_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host398 = 5014025446876792687238400 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host398).trans Erdos23Certificate103R1H8Core.value398_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host398 = 2104647725407970216592000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host398).trans Erdos23Certificate103R1H8Core.value398_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host398 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host398).trans Erdos23Certificate103R1H8Core.value398_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host398 = 2688762412870184660515200 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host398).trans Erdos23Certificate103R1H8Core.value398_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host398 = -904646569536000000000000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host398).trans Erdos23Certificate103R1H8Core.value398_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host398 = -11378478200671375348665600 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host398).trans Erdos23Certificate103R1H8Core.value398_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host398 = 812600761084493282956800 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host398).trans Erdos23Certificate103R1H8Core.value398_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host398 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host398).trans Erdos23Certificate103R1H8Core.value398_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host398 = -689927670313673027483520 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host398).trans Erdos23Certificate103R1H8Core.value398_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host398 = 64789503636575150919360 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host398).trans Erdos23Certificate103R1H8Core.value398_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host398 = 1597517139336764920988160 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host398).trans Erdos23Certificate103R1H8Core.value398_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host398 = -58178640075443403598080 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host398).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked399 : score (matrix 8 0x82365b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host399 = matrix 8 0x82365b3 :=
    padded_eq 0x82365b3 Erdos23Certificate103R1H8Core.padding399 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host399 = 1246199082508800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host399).trans Erdos23Certificate103R1H8Core.value399_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host399 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host399).trans Erdos23Certificate103R1H8Core.value399_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host399 = 652327150176000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host399).trans Erdos23Certificate103R1H8Core.value399_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host399 = -7038728098129827734155200 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host399).trans Erdos23Certificate103R1H8Core.value399_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host399 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host399).trans Erdos23Certificate103R1H8Core.value399_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host399 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host399).trans Erdos23Certificate103R1H8Core.value399_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host399 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host399).trans Erdos23Certificate103R1H8Core.value399_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host399 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host399).trans Erdos23Certificate103R1H8Core.value399_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host399 = 807656299247336954860800 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host399).trans Erdos23Certificate103R1H8Core.value399_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host399 = 161982213501136713811200 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host399).trans Erdos23Certificate103R1H8Core.value399_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host399 = 2504569496103418392432000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host399).trans Erdos23Certificate103R1H8Core.value399_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host399 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host399).trans Erdos23Certificate103R1H8Core.value399_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host399 = -211563539158819123036800 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host399).trans Erdos23Certificate103R1H8Core.value399_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host399 = -411910715232000000000000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host399).trans Erdos23Certificate103R1H8Core.value399_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host399 = -5129704524344061476736000 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host399).trans Erdos23Certificate103R1H8Core.value399_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host399 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host399).trans Erdos23Certificate103R1H8Core.value399_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host399 = 6567450333161596132723200 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host399).trans Erdos23Certificate103R1H8Core.value399_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host399 = 751886133659119006810560 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host399).trans Erdos23Certificate103R1H8Core.value399_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host399 = 414382853835581639368320 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host399).trans Erdos23Certificate103R1H8Core.value399_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host399 = -372773092463154091151040 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host399).trans Erdos23Certificate103R1H8Core.value399_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host399 = -58226407134873585072960 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host399).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked400 : score (matrix 8 0x92365b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host400 = matrix 8 0x92365b3 :=
    padded_eq 0x92365b3 Erdos23Certificate103R1H8Core.padding400 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host400 = -2571298648473600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host400).trans Erdos23Certificate103R1H8Core.value400_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host400 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host400).trans Erdos23Certificate103R1H8Core.value400_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host400 = 1151977500288000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host400).trans Erdos23Certificate103R1H8Core.value400_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host400 = -17784445625570543073592320 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host400).trans Erdos23Certificate103R1H8Core.value400_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host400 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host400).trans Erdos23Certificate103R1H8Core.value400_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host400 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host400).trans Erdos23Certificate103R1H8Core.value400_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host400 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host400).trans Erdos23Certificate103R1H8Core.value400_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host400 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host400).trans Erdos23Certificate103R1H8Core.value400_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host400 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host400).trans Erdos23Certificate103R1H8Core.value400_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host400 = 52784137728000000000000 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host400).trans Erdos23Certificate103R1H8Core.value400_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host400 = 5084179091712000000000000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host400).trans Erdos23Certificate103R1H8Core.value400_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host400 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host400).trans Erdos23Certificate103R1H8Core.value400_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host400 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host400).trans Erdos23Certificate103R1H8Core.value400_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host400 = 161650278144000000000000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host400).trans Erdos23Certificate103R1H8Core.value400_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host400 = 10433995881540181002432000 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host400).trans Erdos23Certificate103R1H8Core.value400_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host400 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host400).trans Erdos23Certificate103R1H8Core.value400_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host400 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host400).trans Erdos23Certificate103R1H8Core.value400_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host400 = -1197250138077534917452800 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host400).trans Erdos23Certificate103R1H8Core.value400_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host400 = 46550684409602312499840 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host400).trans Erdos23Certificate103R1H8Core.value400_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host400 = 4563552268288582372147200 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host400).trans Erdos23Certificate103R1H8Core.value400_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host400 = -58304570011312303966080 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host400).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked401 : score (matrix 8 0xc0365b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host401 = matrix 8 0xc0365b3 :=
    padded_eq 0xc0365b3 Erdos23Certificate103R1H8Core.padding401 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host401 = -490869815846400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host401).trans Erdos23Certificate103R1H8Core.value401_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host401 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host401).trans Erdos23Certificate103R1H8Core.value401_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host401 = -976805663904000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host401).trans Erdos23Certificate103R1H8Core.value401_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host401 = -8358146928773741899975680 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host401).trans Erdos23Certificate103R1H8Core.value401_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host401 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host401).trans Erdos23Certificate103R1H8Core.value401_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host401 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host401).trans Erdos23Certificate103R1H8Core.value401_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host401 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host401).trans Erdos23Certificate103R1H8Core.value401_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host401 = 1758049211938435605504000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host401).trans Erdos23Certificate103R1H8Core.value401_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host401 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host401).trans Erdos23Certificate103R1H8Core.value401_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host401 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host401).trans Erdos23Certificate103R1H8Core.value401_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host401 = -2438057342629300095648000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host401).trans Erdos23Certificate103R1H8Core.value401_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host401 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host401).trans Erdos23Certificate103R1H8Core.value401_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host401 = 3263551889030596343635200 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host401).trans Erdos23Certificate103R1H8Core.value401_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host401 = 15889638604542343337548800 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host401).trans Erdos23Certificate103R1H8Core.value401_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host401 = -10374107786672239850169600 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host401).trans Erdos23Certificate103R1H8Core.value401_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host401 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host401).trans Erdos23Certificate103R1H8Core.value401_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host401 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host401).trans Erdos23Certificate103R1H8Core.value401_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host401 = -1122952247349007350872640 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host401).trans Erdos23Certificate103R1H8Core.value401_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host401 = 1225078126713141892588800 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host401).trans Erdos23Certificate103R1H8Core.value401_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host401 = 1566477322118443386570240 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host401).trans Erdos23Certificate103R1H8Core.value401_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host401 = -58144630831728630818880 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host401).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked402 : score (matrix 8 0xce5b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host402 = matrix 8 0xce5b3 :=
    padded_eq 0xce5b3 Erdos23Certificate103R1H8Core.padding402 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host402 = 6594883537305600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host402).trans Erdos23Certificate103R1H8Core.value402_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host402 = 151816568832000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host402).trans Erdos23Certificate103R1H8Core.value402_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host402 = 1220264826336000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host402).trans Erdos23Certificate103R1H8Core.value402_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host402 = 6682058060954009815722240 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host402).trans Erdos23Certificate103R1H8Core.value402_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host402 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host402).trans Erdos23Certificate103R1H8Core.value402_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host402 = 9203107425571771947417600 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host402).trans Erdos23Certificate103R1H8Core.value402_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host402 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host402).trans Erdos23Certificate103R1H8Core.value402_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host402 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host402).trans Erdos23Certificate103R1H8Core.value402_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host402 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host402).trans Erdos23Certificate103R1H8Core.value402_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host402 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host402).trans Erdos23Certificate103R1H8Core.value402_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host402 = -34402660407959808101068800 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host402).trans Erdos23Certificate103R1H8Core.value402_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host402 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host402).trans Erdos23Certificate103R1H8Core.value402_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host402 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host402).trans Erdos23Certificate103R1H8Core.value402_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host402 = -2713939708608000000000000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host402).trans Erdos23Certificate103R1H8Core.value402_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host402 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host402).trans Erdos23Certificate103R1H8Core.value402_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host402 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host402).trans Erdos23Certificate103R1H8Core.value402_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host402 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host402).trans Erdos23Certificate103R1H8Core.value402_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host402 = 612478897080900397286400 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host402).trans Erdos23Certificate103R1H8Core.value402_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host402 = 421844176634577585408000 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host402).trans Erdos23Certificate103R1H8Core.value402_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host402 = 9274394377299608950210560 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host402).trans Erdos23Certificate103R1H8Core.value402_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host402 = -2955752246553339405024000 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host402).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked403 : score (matrix 8 0x2ce5b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host403 = matrix 8 0x2ce5b3 :=
    padded_eq 0x2ce5b3 Erdos23Certificate103R1H8Core.padding403 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host403 = -769940263987200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host403).trans Erdos23Certificate103R1H8Core.value403_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host403 = 107811766272000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host403).trans Erdos23Certificate103R1H8Core.value403_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host403 = -2615701489056000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host403).trans Erdos23Certificate103R1H8Core.value403_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host403 = -150492287990393959453440 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host403).trans Erdos23Certificate103R1H8Core.value403_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host403 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host403).trans Erdos23Certificate103R1H8Core.value403_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host403 = 11349441044256555863020800 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host403).trans Erdos23Certificate103R1H8Core.value403_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host403 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host403).trans Erdos23Certificate103R1H8Core.value403_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host403 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host403).trans Erdos23Certificate103R1H8Core.value403_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host403 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host403).trans Erdos23Certificate103R1H8Core.value403_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host403 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host403).trans Erdos23Certificate103R1H8Core.value403_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host403 = -21407882744486954718604800 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host403).trans Erdos23Certificate103R1H8Core.value403_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host403 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host403).trans Erdos23Certificate103R1H8Core.value403_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host403 = -1653111727811701363699200 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host403).trans Erdos23Certificate103R1H8Core.value403_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host403 = -1073274263633349521164800 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host403).trans Erdos23Certificate103R1H8Core.value403_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host403 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host403).trans Erdos23Certificate103R1H8Core.value403_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host403 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host403).trans Erdos23Certificate103R1H8Core.value403_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host403 = -807008889945600000000000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host403).trans Erdos23Certificate103R1H8Core.value403_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host403 = 20171544752295757169740800 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host403).trans Erdos23Certificate103R1H8Core.value403_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host403 = 692097032561699293401600 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host403).trans Erdos23Certificate103R1H8Core.value403_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host403 = -3901798966227386455726080 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host403).trans Erdos23Certificate103R1H8Core.value403_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host403 = -58316037752573692485120 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host403).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked404 : score (matrix 8 0x4ce5b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host404 = matrix 8 0x4ce5b3 :=
    padded_eq 0x4ce5b3 Erdos23Certificate103R1H8Core.padding404 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host404 = 4626432316224000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host404).trans Erdos23Certificate103R1H8Core.value404_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host404 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host404).trans Erdos23Certificate103R1H8Core.value404_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host404 = 1389498634368000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host404).trans Erdos23Certificate103R1H8Core.value404_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host404 = -2688975239767216029168480 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host404).trans Erdos23Certificate103R1H8Core.value404_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host404 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host404).trans Erdos23Certificate103R1H8Core.value404_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host404 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host404).trans Erdos23Certificate103R1H8Core.value404_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host404 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host404).trans Erdos23Certificate103R1H8Core.value404_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host404 = -114419471879876973696000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host404).trans Erdos23Certificate103R1H8Core.value404_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host404 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host404).trans Erdos23Certificate103R1H8Core.value404_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host404 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host404).trans Erdos23Certificate103R1H8Core.value404_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host404 = 4589271225188509330540800 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host404).trans Erdos23Certificate103R1H8Core.value404_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host404 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host404).trans Erdos23Certificate103R1H8Core.value404_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host404 = 4409825327548834425062400 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host404).trans Erdos23Certificate103R1H8Core.value404_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host404 = -1235732145696000000000000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host404).trans Erdos23Certificate103R1H8Core.value404_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host404 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host404).trans Erdos23Certificate103R1H8Core.value404_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host404 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host404).trans Erdos23Certificate103R1H8Core.value404_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host404 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host404).trans Erdos23Certificate103R1H8Core.value404_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host404 = -9252789235772785148992320 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host404).trans Erdos23Certificate103R1H8Core.value404_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host404 = 1038145548842548940102400 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host404).trans Erdos23Certificate103R1H8Core.value404_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host404 = -2819485283548958664583680 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host404).trans Erdos23Certificate103R1H8Core.value404_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host404 = -58228324492944120734880 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host404).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checkedWindow390 (i : Fin 15) :
    score (matrix 8 (FlagHosts8.masks8[390 + i.val]?.getD 0)) < 0 := by
  fin_cases i
  · exact checked390
  · exact checked391
  · exact checked392
  · exact checked393
  · exact checked394
  · exact checked395
  · exact checked396
  · exact checked397
  · exact checked398
  · exact checked399
  · exact checked400
  · exact checked401
  · exact checked402
  · exact checked403
  · exact checked404
end Erdos23Certificate103R1H8
