import Erdos23Certificate103R1H8CoreBridge
import Erdos23Certificate103R1H8CoreHost360
import Erdos23Certificate103R1H8CoreHost361
import Erdos23Certificate103R1H8CoreHost362
import Erdos23Certificate103R1H8CoreHost363
import Erdos23Certificate103R1H8CoreHost364
import Erdos23Certificate103R1H8CoreHost365
import Erdos23Certificate103R1H8CoreHost366
import Erdos23Certificate103R1H8CoreHost367
import Erdos23Certificate103R1H8CoreHost368
import Erdos23Certificate103R1H8CoreHost369
import Erdos23Certificate103R1H8CoreHost370
import Erdos23Certificate103R1H8CoreHost371
import Erdos23Certificate103R1H8CoreHost372
import Erdos23Certificate103R1H8CoreHost373
import Erdos23Certificate103R1H8CoreHost374

namespace Erdos23Certificate103R1H8
open Erdos23Enumeration
set_option maxHeartbeats 400000
set_option maxRecDepth 12000

theorem checked360 : score (matrix 8 0x800a5b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host360 = matrix 8 0x800a5b3 :=
    padded_eq 0x800a5b3 Erdos23Certificate103R1H8Core.padding360 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host360 = 5072783824627200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host360).trans Erdos23Certificate103R1H8Core.value360_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host360 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host360).trans Erdos23Certificate103R1H8Core.value360_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host360 = -508892030976000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host360).trans Erdos23Certificate103R1H8Core.value360_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host360 = 515945164158759428847360 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host360).trans Erdos23Certificate103R1H8Core.value360_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host360 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host360).trans Erdos23Certificate103R1H8Core.value360_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host360 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host360).trans Erdos23Certificate103R1H8Core.value360_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host360 = 5416409101693964208048000 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host360).trans Erdos23Certificate103R1H8Core.value360_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host360 = 6193857641424420387254400 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host360).trans Erdos23Certificate103R1H8Core.value360_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host360 = 510176146354836629817600 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host360).trans Erdos23Certificate103R1H8Core.value360_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host360 = -8947556037416104558300800 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host360).trans Erdos23Certificate103R1H8Core.value360_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host360 = -2979503737366109317228800 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host360).trans Erdos23Certificate103R1H8Core.value360_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host360 = -5033877765940173353702400 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host360).trans Erdos23Certificate103R1H8Core.value360_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host360 = -2805768708147460593734400 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host360).trans Erdos23Certificate103R1H8Core.value360_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host360 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host360).trans Erdos23Certificate103R1H8Core.value360_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host360 = 3404767466001950909683200 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host360).trans Erdos23Certificate103R1H8Core.value360_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host360 = -789303473240180003136000 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host360).trans Erdos23Certificate103R1H8Core.value360_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host360 = -643294048537146728908800 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host360).trans Erdos23Certificate103R1H8Core.value360_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host360 = -370839199443793178352960 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host360).trans Erdos23Certificate103R1H8Core.value360_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host360 = 465129338290108493992800 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host360).trans Erdos23Certificate103R1H8Core.value360_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host360 = 441748052449262559782400 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host360).trans Erdos23Certificate103R1H8Core.value360_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host360 = -58218266066465115938400 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host360).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked361 : score (matrix 8 0x825b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host361 = matrix 8 0x825b3 :=
    padded_eq 0x825b3 Erdos23Certificate103R1H8Core.padding361 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host361 = 5894797542681600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host361).trans Erdos23Certificate103R1H8Core.value361_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host361 = 283830976512000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host361).trans Erdos23Certificate103R1H8Core.value361_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host361 = 558040546368000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host361).trans Erdos23Certificate103R1H8Core.value361_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host361 = 1972047342889808066079360 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host361).trans Erdos23Certificate103R1H8Core.value361_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host361 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host361).trans Erdos23Certificate103R1H8Core.value361_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host361 = -1386150025765007958259200 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host361).trans Erdos23Certificate103R1H8Core.value361_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host361 = 25019149982223746403820800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host361).trans Erdos23Certificate103R1H8Core.value361_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host361 = -24074017215193813612838400 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host361).trans Erdos23Certificate103R1H8Core.value361_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host361 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host361).trans Erdos23Certificate103R1H8Core.value361_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host361 = 257496367485136713811200 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host361).trans Erdos23Certificate103R1H8Core.value361_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host361 = -2432110403592230916700800 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host361).trans Erdos23Certificate103R1H8Core.value361_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host361 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host361).trans Erdos23Certificate103R1H8Core.value361_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host361 = -4951787683120035209164800 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host361).trans Erdos23Certificate103R1H8Core.value361_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host361 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host361).trans Erdos23Certificate103R1H8Core.value361_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host361 = 609086688489906969225600 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host361).trans Erdos23Certificate103R1H8Core.value361_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host361 = -6313136761531610549683200 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host361).trans Erdos23Certificate103R1H8Core.value361_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host361 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host361).trans Erdos23Certificate103R1H8Core.value361_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host361 = 221309094137556325798080 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host361).trans Erdos23Certificate103R1H8Core.value361_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host361 = 2496775099355996197851840 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host361).trans Erdos23Certificate103R1H8Core.value361_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host361 = 1786449067190336565282240 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host361).trans Erdos23Certificate103R1H8Core.value361_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host361 = -58219381868611004777280 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host361).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked362 : score (matrix 8 0x20825b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host362 = matrix 8 0x20825b3 :=
    padded_eq 0x20825b3 Erdos23Certificate103R1H8Core.padding362 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host362 = 3862852523366400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host362).trans Erdos23Certificate103R1H8Core.value362_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host362 = 239826173952000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host362).trans Erdos23Certificate103R1H8Core.value362_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host362 = -548915448288000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host362).trans Erdos23Certificate103R1H8Core.value362_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host362 = 532527136888657034020800 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host362).trans Erdos23Certificate103R1H8Core.value362_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host362 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host362).trans Erdos23Certificate103R1H8Core.value362_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host362 = 113014781065353499180800 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host362).trans Erdos23Certificate103R1H8Core.value362_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host362 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host362).trans Erdos23Certificate103R1H8Core.value362_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host362 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host362).trans Erdos23Certificate103R1H8Core.value362_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host362 = -7107114676502457009734400 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host362).trans Erdos23Certificate103R1H8Core.value362_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host362 = 5048200400344178812876800 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host362).trans Erdos23Certificate103R1H8Core.value362_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host362 = -4285628589923948883283200 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host362).trans Erdos23Certificate103R1H8Core.value362_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host362 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host362).trans Erdos23Certificate103R1H8Core.value362_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host362 = -1542140318855171420985600 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host362).trans Erdos23Certificate103R1H8Core.value362_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host362 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host362).trans Erdos23Certificate103R1H8Core.value362_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host362 = 1338666317077354530796800 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host362).trans Erdos23Certificate103R1H8Core.value362_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host362 = -2046450310120212487574400 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host362).trans Erdos23Certificate103R1H8Core.value362_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host362 = 638982826605932284108800 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host362).trans Erdos23Certificate103R1H8Core.value362_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host362 = 235226759911066494144000 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host362).trans Erdos23Certificate103R1H8Core.value362_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host362 = 1876634688601908297493440 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host362).trans Erdos23Certificate103R1H8Core.value362_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host362 = 1586105693158526090828160 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host362).trans Erdos23Certificate103R1H8Core.value362_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host362 = -58212042718412758128000 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host362).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked363 : score (matrix 8 0x40825b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host363 = matrix 8 0x40825b3 :=
    padded_eq 0x40825b3 Erdos23Certificate103R1H8Core.padding363 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host363 = 4752560263680000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host363).trans Erdos23Certificate103R1H8Core.value363_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host363 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host363).trans Erdos23Certificate103R1H8Core.value363_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host363 = -649661376000000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host363).trans Erdos23Certificate103R1H8Core.value363_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host363 = 531414722409735232207680 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host363).trans Erdos23Certificate103R1H8Core.value363_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host363 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host363).trans Erdos23Certificate103R1H8Core.value363_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host363 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host363).trans Erdos23Certificate103R1H8Core.value363_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host363 = 18844743620725305091430400 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host363).trans Erdos23Certificate103R1H8Core.value363_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host363 = -7969905783548930413209600 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host363).trans Erdos23Certificate103R1H8Core.value363_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host363 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host363).trans Erdos23Certificate103R1H8Core.value363_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host363 = 1942848811347254431603200 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host363).trans Erdos23Certificate103R1H8Core.value363_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host363 = 1568773269086279394643200 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host363).trans Erdos23Certificate103R1H8Core.value363_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host363 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host363).trans Erdos23Certificate103R1H8Core.value363_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host363 = -14599170750754222430515200 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host363).trans Erdos23Certificate103R1H8Core.value363_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host363 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host363).trans Erdos23Certificate103R1H8Core.value363_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host363 = 1338666317077354530796800 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host363).trans Erdos23Certificate103R1H8Core.value363_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host363 = -3861856220799410431315200 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host363).trans Erdos23Certificate103R1H8Core.value363_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host363 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host363).trans Erdos23Certificate103R1H8Core.value363_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host363 = 442618188275112651596160 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host363).trans Erdos23Certificate103R1H8Core.value363_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host363 = -1976160511390794745451520 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host363).trans Erdos23Certificate103R1H8Core.value363_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host363 = -423141814221435548810880 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host363).trans Erdos23Certificate103R1H8Core.value363_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host363 = -58271264113752237024960 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host363).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked364 : score (matrix 8 0x80825b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host364 = matrix 8 0x80825b3 :=
    padded_eq 0x80825b3 Erdos23Certificate103R1H8Core.padding364 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host364 = 1537026689548800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host364).trans Erdos23Certificate103R1H8Core.value364_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host364 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host364).trans Erdos23Certificate103R1H8Core.value364_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host364 = -1851534921600000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host364).trans Erdos23Certificate103R1H8Core.value364_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host364 = -629135673430191933920640 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host364).trans Erdos23Certificate103R1H8Core.value364_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host364 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host364).trans Erdos23Certificate103R1H8Core.value364_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host364 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host364).trans Erdos23Certificate103R1H8Core.value364_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host364 = 4692085174123355903558400 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host364).trans Erdos23Certificate103R1H8Core.value364_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host364 = -11765719004254011592761600 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host364).trans Erdos23Certificate103R1H8Core.value364_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host364 = 2690764572334447602691200 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host364).trans Erdos23Certificate103R1H8Core.value364_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host364 = -494029285341800343724800 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host364).trans Erdos23Certificate103R1H8Core.value364_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host364 = -2066426073354316061865600 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host364).trans Erdos23Certificate103R1H8Core.value364_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host364 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host364).trans Erdos23Certificate103R1H8Core.value364_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host364 = -6589883904575748935673600 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host364).trans Erdos23Certificate103R1H8Core.value364_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host364 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host364).trans Erdos23Certificate103R1H8Core.value364_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host364 = 5934324737385906969225600 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host364).trans Erdos23Certificate103R1H8Core.value364_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host364 = -645497529460783969132800 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host364).trans Erdos23Certificate103R1H8Core.value364_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host364 = 70251830995591056153600 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host364).trans Erdos23Certificate103R1H8Core.value364_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host364 = 96831960106172342647680 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host364).trans Erdos23Certificate103R1H8Core.value364_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host364 = 197219526349363292415360 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host364).trans Erdos23Certificate103R1H8Core.value364_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host364 = -108986035615688506839360 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host364).trans Erdos23Certificate103R1H8Core.value364_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host364 = -8932707936788904177226560 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host364).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked365 : score (matrix 8 0xc0825b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host365 = matrix 8 0xc0825b3 :=
    padded_eq 0xc0825b3 Erdos23Certificate103R1H8Core.padding365 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host365 = -11305480320000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host365).trans Erdos23Certificate103R1H8Core.value365_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host365 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host365).trans Erdos23Certificate103R1H8Core.value365_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host365 = 259864550400000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host365).trans Erdos23Certificate103R1H8Core.value365_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host365 = -2069768293910264767792320 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host365).trans Erdos23Certificate103R1H8Core.value365_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host365 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host365).trans Erdos23Certificate103R1H8Core.value365_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host365 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host365).trans Erdos23Certificate103R1H8Core.value365_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host365 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host365).trans Erdos23Certificate103R1H8Core.value365_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host365 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host365).trans Erdos23Certificate103R1H8Core.value365_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host365 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host365).trans Erdos23Certificate103R1H8Core.value365_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host365 = 419478580986273427622400 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host365).trans Erdos23Certificate103R1H8Core.value365_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host365 = -3382949592032638415443200 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host365).trans Erdos23Certificate103R1H8Core.value365_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host365 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host365).trans Erdos23Certificate103R1H8Core.value365_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host365 = -16784024756740003595980800 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host365).trans Erdos23Certificate103R1H8Core.value365_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host365 = 3501412317175875111091200 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host365).trans Erdos23Certificate103R1H8Core.value365_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host365 = 6663904365973354530796800 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host365).trans Erdos23Certificate103R1H8Core.value365_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host365 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host365).trans Erdos23Certificate103R1H8Core.value365_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host365 = 6517604029253391540172800 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host365).trans Erdos23Certificate103R1H8Core.value365_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host365 = 206494287057224474209920 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host365).trans Erdos23Certificate103R1H8Core.value365_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host365 = 4151041355071517564895360 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host365).trans Erdos23Certificate103R1H8Core.value365_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host365 = 470091322782271660456320 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host365).trans Erdos23Certificate103R1H8Core.value365_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host365 = -58157314302998469971520 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host365).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked366 : score (matrix 8 0x8a5b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host366 = matrix 8 0x8a5b3 :=
    padded_eq 0x8a5b3 Erdos23Certificate103R1H8Core.padding366 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host366 = 8507336304384000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host366).trans Erdos23Certificate103R1H8Core.value366_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host366 = 239826173952000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host366).trans Erdos23Certificate103R1H8Core.value366_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host366 = 673372872576000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host366).trans Erdos23Certificate103R1H8Core.value366_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host366 = 1904239858100737220028960 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host366).trans Erdos23Certificate103R1H8Core.value366_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host366 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host366).trans Erdos23Certificate103R1H8Core.value366_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host366 = -99914176060203068832000 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host366).trans Erdos23Certificate103R1H8Core.value366_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host366 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host366).trans Erdos23Certificate103R1H8Core.value366_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host366 = 1117848797174720575123200 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host366).trans Erdos23Certificate103R1H8Core.value366_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host366 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host366).trans Erdos23Certificate103R1H8Core.value366_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host366 = 74149145856000000000000 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host366).trans Erdos23Certificate103R1H8Core.value366_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host366 = -4951318014201169712160000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host366).trans Erdos23Certificate103R1H8Core.value366_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host366 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host366).trans Erdos23Certificate103R1H8Core.value366_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host366 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host366).trans Erdos23Certificate103R1H8Core.value366_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host366 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host366).trans Erdos23Certificate103R1H8Core.value366_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host366 = -7965206645988456197395200 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host366).trans Erdos23Certificate103R1H8Core.value366_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host366 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host366).trans Erdos23Certificate103R1H8Core.value366_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host366 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host366).trans Erdos23Certificate103R1H8Core.value366_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host366 = 0 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host366).trans Erdos23Certificate103R1H8Core.value366_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host366 = 507736621762223789050080 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host366).trans Erdos23Certificate103R1H8Core.value366_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host366 = -66391373839579468247040 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host366).trans Erdos23Certificate103R1H8Core.value366_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host366 = -58320436283726862432000 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host366).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked367 : score (matrix 8 0x28a5b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host367 = matrix 8 0x28a5b3 :=
    padded_eq 0x28a5b3 Erdos23Certificate103R1H8Core.padding367 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host367 = 6585210687283200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host367).trans Erdos23Certificate103R1H8Core.value367_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host367 = 195821371392000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host367).trans Erdos23Certificate103R1H8Core.value367_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host367 = -534850068096000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host367).trans Erdos23Certificate103R1H8Core.value367_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host367 = 1563565831625069074224480 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host367).trans Erdos23Certificate103R1H8Core.value367_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host367 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host367).trans Erdos23Certificate103R1H8Core.value367_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host367 = -1342104251200123987430400 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host367).trans Erdos23Certificate103R1H8Core.value367_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host367 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host367).trans Erdos23Certificate103R1H8Core.value367_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host367 = -7778210761084968646502400 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host367).trans Erdos23Certificate103R1H8Core.value367_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host367 = -2275103917739321822937600 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host367).trans Erdos23Certificate103R1H8Core.value367_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host367 = 3220393496165786121868800 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host367).trans Erdos23Certificate103R1H8Core.value367_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host367 = -1630432206144000000000000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host367).trans Erdos23Certificate103R1H8Core.value367_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host367 = -1168250955227479955750400 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host367).trans Erdos23Certificate103R1H8Core.value367_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host367 = -3436938553813873972876800 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host367).trans Erdos23Certificate103R1H8Core.value367_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host367 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host367).trans Erdos23Certificate103R1H8Core.value367_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host367 = 8741111596519967496806400 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host367).trans Erdos23Certificate103R1H8Core.value367_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host367 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host367).trans Erdos23Certificate103R1H8Core.value367_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host367 = -674030241446400000000000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host367).trans Erdos23Certificate103R1H8Core.value367_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host367 = 1273887302411420599518720 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host367).trans Erdos23Certificate103R1H8Core.value367_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host367 = -1272624577952433961362720 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host367).trans Erdos23Certificate103R1H8Core.value367_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host367 = -1525621997616491919354240 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host367).trans Erdos23Certificate103R1H8Core.value367_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host367 = -58177244923650973796160 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host367).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked368 : score (matrix 8 0x48a5b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host368 = matrix 8 0x48a5b3 :=
    padded_eq 0x48a5b3 Erdos23Certificate103R1H8Core.padding368 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host368 = 8285375478643200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host368).trans Erdos23Certificate103R1H8Core.value368_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host368 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host368).trans Erdos23Certificate103R1H8Core.value368_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host368 = 1095138714528000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host368).trans Erdos23Certificate103R1H8Core.value368_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host368 = 1567246362546049195296960 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host368).trans Erdos23Certificate103R1H8Core.value368_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host368 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host368).trans Erdos23Certificate103R1H8Core.value368_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host368 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host368).trans Erdos23Certificate103R1H8Core.value368_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host368 = -6302584144364011095744000 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host368).trans Erdos23Certificate103R1H8Core.value368_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host368 = 7695192898616176780992000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host368).trans Erdos23Certificate103R1H8Core.value368_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host368 = 818068463918964377107200 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host368).trans Erdos23Certificate103R1H8Core.value368_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host368 = 7117399792295413374988800 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host368).trans Erdos23Certificate103R1H8Core.value368_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host368 = 2859312548736000000000000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host368).trans Erdos23Certificate103R1H8Core.value368_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host368 = -10623503256723803170022400 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host368).trans Erdos23Certificate103R1H8Core.value368_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host368 = -2882070147732226560518400 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host368).trans Erdos23Certificate103R1H8Core.value368_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host368 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host368).trans Erdos23Certificate103R1H8Core.value368_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host368 = -9251496537706523928700800 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host368).trans Erdos23Certificate103R1H8Core.value368_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host368 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host368).trans Erdos23Certificate103R1H8Core.value368_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host368 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host368).trans Erdos23Certificate103R1H8Core.value368_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host368 = 293073860736604547904000 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host368).trans Erdos23Certificate103R1H8Core.value368_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host368 = -3966133208327553781920 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host368).trans Erdos23Certificate103R1H8Core.value368_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host368 = -725450517575072120202240 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host368).trans Erdos23Certificate103R1H8Core.value368_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host368 = -58262617289556152680800 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host368).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked369 : score (matrix 8 0x108a5b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host369 = matrix 8 0x108a5b3 :=
    padded_eq 0x108a5b3 Erdos23Certificate103R1H8Core.padding369 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host369 = 2872281600230400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host369).trans Erdos23Certificate103R1H8Core.value369_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host369 = 195821371392000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host369).trans Erdos23Certificate103R1H8Core.value369_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host369 = -679375984896000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host369).trans Erdos23Certificate103R1H8Core.value369_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host369 = 369616483673572300612800 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host369).trans Erdos23Certificate103R1H8Core.value369_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host369 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host369).trans Erdos23Certificate103R1H8Core.value369_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host369 = -313648525073609874412800 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host369).trans Erdos23Certificate103R1H8Core.value369_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host369 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host369).trans Erdos23Certificate103R1H8Core.value369_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host369 = -7097257740085774164403200 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host369).trans Erdos23Certificate103R1H8Core.value369_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host369 = -805662861749778470745600 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host369).trans Erdos23Certificate103R1H8Core.value369_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host369 = 986350979003636938752000 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host369).trans Erdos23Certificate103R1H8Core.value369_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host369 = 7853159953399658497315200 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host369).trans Erdos23Certificate103R1H8Core.value369_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host369 = 2771591826186480982579200 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host369).trans Erdos23Certificate103R1H8Core.value369_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host369 = -2742270827258668120185600 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host369).trans Erdos23Certificate103R1H8Core.value369_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host369 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host369).trans Erdos23Certificate103R1H8Core.value369_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host369 = -4607971252437885825859200 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host369).trans Erdos23Certificate103R1H8Core.value369_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host369 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host369).trans Erdos23Certificate103R1H8Core.value369_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host369 = 1551660479088022725638400 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host369).trans Erdos23Certificate103R1H8Core.value369_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host369 = -238851859205484103900800 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host369).trans Erdos23Certificate103R1H8Core.value369_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host369 = -418850725813094193745440 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host369).trans Erdos23Certificate103R1H8Core.value369_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host369 = 245240030443289273557440 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host369).trans Erdos23Certificate103R1H8Core.value369_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host369 = -58167053103234034797600 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host369).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked370 : score (matrix 8 0x308a5b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host370 = matrix 8 0x308a5b3 :=
    padded_eq 0x308a5b3 Erdos23Certificate103R1H8Core.padding370 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host370 = -1121017243852800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host370).trans Erdos23Certificate103R1H8Core.value370_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host370 = 151816568832000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host370).trans Erdos23Certificate103R1H8Core.value370_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host370 = -1808129633184000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host370).trans Erdos23Certificate103R1H8Core.value370_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host370 = -2225915580992134127155200 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host370).trans Erdos23Certificate103R1H8Core.value370_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host370 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host370).trans Erdos23Certificate103R1H8Core.value370_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host370 = 361251188359270730265600 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host370).trans Erdos23Certificate103R1H8Core.value370_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host370 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host370).trans Erdos23Certificate103R1H8Core.value370_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host370 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host370).trans Erdos23Certificate103R1H8Core.value370_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host370 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host370).trans Erdos23Certificate103R1H8Core.value370_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host370 = -650437760500647317971200 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host370).trans Erdos23Certificate103R1H8Core.value370_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host370 = -12523875073920000000000000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host370).trans Erdos23Certificate103R1H8Core.value370_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host370 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host370).trans Erdos23Certificate103R1H8Core.value370_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host370 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host370).trans Erdos23Certificate103R1H8Core.value370_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host370 = 19066780375891273388736000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host370).trans Erdos23Certificate103R1H8Core.value370_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host370 = -1667969369859803775379200 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host370).trans Erdos23Certificate103R1H8Core.value370_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host370 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host370).trans Erdos23Certificate103R1H8Core.value370_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host370 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host370).trans Erdos23Certificate103R1H8Core.value370_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host370 = 0 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host370).trans Erdos23Certificate103R1H8Core.value370_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host370 = -102836228488997803302240 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host370).trans Erdos23Certificate103R1H8Core.value370_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host370 = 462175500934568149954560 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host370).trans Erdos23Certificate103R1H8Core.value370_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host370 = -58157256781270754851680 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host370).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked371 : score (matrix 8 0x408a5b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host371 = matrix 8 0x408a5b3 :=
    padded_eq 0x408a5b3 Erdos23Certificate103R1H8Core.padding371 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host371 = 5255096037696000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host371).trans Erdos23Certificate103R1H8Core.value371_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host371 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host371).trans Erdos23Certificate103R1H8Core.value371_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host371 = -557081441568000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host371).trans Erdos23Certificate103R1H8Core.value371_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host371 = -829611208862485512691680 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host371).trans Erdos23Certificate103R1H8Core.value371_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host371 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host371).trans Erdos23Certificate103R1H8Core.value371_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host371 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host371).trans Erdos23Certificate103R1H8Core.value371_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host371 = 4890603042328152806438400 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host371).trans Erdos23Certificate103R1H8Core.value371_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host371 = -5932318595059013225500800 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host371).trans Erdos23Certificate103R1H8Core.value371_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host371 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host371).trans Erdos23Certificate103R1H8Core.value371_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host371 = -821241559195273841068800 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host371).trans Erdos23Certificate103R1H8Core.value371_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host371 = 4344649471703535945091200 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host371).trans Erdos23Certificate103R1H8Core.value371_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host371 = -7439068973105404465363200 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host371).trans Erdos23Certificate103R1H8Core.value371_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host371 = 3561112907670851084102400 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host371).trans Erdos23Certificate103R1H8Core.value371_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host371 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host371).trans Erdos23Certificate103R1H8Core.value371_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host371 = -5164863248529126880387200 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host371).trans Erdos23Certificate103R1H8Core.value371_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host371 = -1775509449800070389097600 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host371).trans Erdos23Certificate103R1H8Core.value371_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host371 = 4811749151002581045830400 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host371).trans Erdos23Certificate103R1H8Core.value371_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host371 = 252644057523019987255680 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host371).trans Erdos23Certificate103R1H8Core.value371_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host371 = -145452260694540882830400 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host371).trans Erdos23Certificate103R1H8Core.value371_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host371 = -508940539727210812200960 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host371).trans Erdos23Certificate103R1H8Core.value371_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host371 = -58232608616985140422560 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host371).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked372 : score (matrix 8 0x448a5b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host372 = matrix 8 0x448a5b3 :=
    padded_eq 0x448a5b3 Erdos23Certificate103R1H8Core.padding372 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host372 = 3666607766553600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host372).trans Erdos23Certificate103R1H8Core.value372_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host372 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host372).trans Erdos23Certificate103R1H8Core.value372_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host372 = 98882370624000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host372).trans Erdos23Certificate103R1H8Core.value372_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host372 = -2303012812169239769451840 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host372).trans Erdos23Certificate103R1H8Core.value372_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host372 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host372).trans Erdos23Certificate103R1H8Core.value372_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host372 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host372).trans Erdos23Certificate103R1H8Core.value372_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host372 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host372).trans Erdos23Certificate103R1H8Core.value372_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host372 = -2517711558219428629248000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host372).trans Erdos23Certificate103R1H8Core.value372_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host372 = 293223592425494794924800 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host372).trans Erdos23Certificate103R1H8Core.value372_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host372 = 131268432537995959756800 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host372).trans Erdos23Certificate103R1H8Core.value372_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host372 = 811953863560032103699200 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host372).trans Erdos23Certificate103R1H8Core.value372_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host372 = -6746426500541871833164800 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host372).trans Erdos23Certificate103R1H8Core.value372_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host372 = 1027057473319692415219200 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host372).trans Erdos23Certificate103R1H8Core.value372_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host372 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host372).trans Erdos23Certificate103R1H8Core.value372_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host372 = 9595648776696089005900800 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host372).trans Erdos23Certificate103R1H8Core.value372_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host372 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host372).trans Erdos23Certificate103R1H8Core.value372_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host372 = -3243724127121779131910400 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host372).trans Erdos23Certificate103R1H8Core.value372_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host372 = -455930026636521685015680 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host372).trans Erdos23Certificate103R1H8Core.value372_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host372 = -886892169586707564551040 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host372).trans Erdos23Certificate103R1H8Core.value372_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host372 = 470703873033280670204160 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host372).trans Erdos23Certificate103R1H8Core.value372_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host372 = -58351045525363663636800 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host372).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked373 : score (matrix 8 0x608a5b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host373 = matrix 8 0x608a5b3 :=
    padded_eq 0x608a5b3 Erdos23Certificate103R1H8Core.padding373 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host373 = 1792259063539200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host373).trans Erdos23Certificate103R1H8Core.value373_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host373 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host373).trans Erdos23Certificate103R1H8Core.value373_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host373 = -700687345536000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host373).trans Erdos23Certificate103R1H8Core.value373_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host373 = -2364234583289650432107840 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host373).trans Erdos23Certificate103R1H8Core.value373_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host373 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host373).trans Erdos23Certificate103R1H8Core.value373_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host373 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host373).trans Erdos23Certificate103R1H8Core.value373_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host373 = 7088550093614337556348800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host373).trans Erdos23Certificate103R1H8Core.value373_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host373 = -2220803355061642062240000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host373).trans Erdos23Certificate103R1H8Core.value373_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host373 = -858328649391811786905600 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host373).trans Erdos23Certificate103R1H8Core.value373_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host373 = 77481552810484456560000 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host373).trans Erdos23Certificate103R1H8Core.value373_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host373 = -3220815626784000000000000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host373).trans Erdos23Certificate103R1H8Core.value373_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host373 = 915374332928774294496000 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host373).trans Erdos23Certificate103R1H8Core.value373_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host373 = -2494759880769842468246400 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host373).trans Erdos23Certificate103R1H8Core.value373_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host373 = 2518197555771800524656000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host373).trans Erdos23Certificate103R1H8Core.value373_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host373 = -2178680241105810299030400 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host373).trans Erdos23Certificate103R1H8Core.value373_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host373 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host373).trans Erdos23Certificate103R1H8Core.value373_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host373 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host373).trans Erdos23Certificate103R1H8Core.value373_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host373 = -1575915900093152685759360 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host373).trans Erdos23Certificate103R1H8Core.value373_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host373 = 669392567102675272392000 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host373).trans Erdos23Certificate103R1H8Core.value373_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host373 = 2494769658746239664436480 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host373).trans Erdos23Certificate103R1H8Core.value373_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host373 = -58200757518397965400320 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host373).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked374 : score (matrix 8 0xc08a5b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host374 = matrix 8 0xc08a5b3 :=
    padded_eq 0xc08a5b3 Erdos23Certificate103R1H8Core.padding374 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host374 = 823906892160000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host374).trans Erdos23Certificate103R1H8Core.value374_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host374 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host374).trans Erdos23Certificate103R1H8Core.value374_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host374 = 244339598112000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host374).trans Erdos23Certificate103R1H8Core.value374_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host374 = -3563462275825708245412320 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host374).trans Erdos23Certificate103R1H8Core.value374_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host374 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host374).trans Erdos23Certificate103R1H8Core.value374_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host374 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host374).trans Erdos23Certificate103R1H8Core.value374_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host374 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host374).trans Erdos23Certificate103R1H8Core.value374_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host374 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host374).trans Erdos23Certificate103R1H8Core.value374_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host374 = 1028397020286198890822400 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host374).trans Erdos23Certificate103R1H8Core.value374_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host374 = 1276788374601742201824000 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host374).trans Erdos23Certificate103R1H8Core.value374_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host374 = 749042088192878145062400 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host374).trans Erdos23Certificate103R1H8Core.value374_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host374 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host374).trans Erdos23Certificate103R1H8Core.value374_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host374 = -4266135138471713196364800 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host374).trans Erdos23Certificate103R1H8Core.value374_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host374 = -4566783610223063810937600 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host374).trans Erdos23Certificate103R1H8Core.value374_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host374 = 4589859439134693811123200 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host374).trans Erdos23Certificate103R1H8Core.value374_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host374 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host374).trans Erdos23Certificate103R1H8Core.value374_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host374 = 4581849249241279828416000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host374).trans Erdos23Certificate103R1H8Core.value374_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host374 = -325816169954968845671040 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host374).trans Erdos23Certificate103R1H8Core.value374_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host374 = -16436060265336147232800 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host374).trans Erdos23Certificate103R1H8Core.value374_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host374 = -613752061791409331214720 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host374).trans Erdos23Certificate103R1H8Core.value374_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host374 = -58202654803406699585280 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host374).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checkedWindow360 (i : Fin 15) :
    score (matrix 8 (FlagHosts8.masks8[360 + i.val]?.getD 0)) < 0 := by
  fin_cases i
  · exact checked360
  · exact checked361
  · exact checked362
  · exact checked363
  · exact checked364
  · exact checked365
  · exact checked366
  · exact checked367
  · exact checked368
  · exact checked369
  · exact checked370
  · exact checked371
  · exact checked372
  · exact checked373
  · exact checked374
end Erdos23Certificate103R1H8
