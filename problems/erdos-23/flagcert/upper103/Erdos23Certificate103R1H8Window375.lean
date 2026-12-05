import Erdos23Certificate103R1H8CoreBridge
import Erdos23Certificate103R1H8CoreHost375
import Erdos23Certificate103R1H8CoreHost376
import Erdos23Certificate103R1H8CoreHost377
import Erdos23Certificate103R1H8CoreHost378
import Erdos23Certificate103R1H8CoreHost379
import Erdos23Certificate103R1H8CoreHost380
import Erdos23Certificate103R1H8CoreHost381
import Erdos23Certificate103R1H8CoreHost382
import Erdos23Certificate103R1H8CoreHost383
import Erdos23Certificate103R1H8CoreHost384
import Erdos23Certificate103R1H8CoreHost385
import Erdos23Certificate103R1H8CoreHost386
import Erdos23Certificate103R1H8CoreHost387
import Erdos23Certificate103R1H8CoreHost388
import Erdos23Certificate103R1H8CoreHost389

namespace Erdos23Certificate103R1H8
open Erdos23Enumeration
set_option maxHeartbeats 400000
set_option maxRecDepth 12000

theorem checked375 : score (matrix 8 0xc48a5b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host375 = matrix 8 0xc48a5b3 :=
    padded_eq 0xc48a5b3 Erdos23Certificate103R1H8Core.padding375 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host375 = -878029555507200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host375).trans Erdos23Certificate103R1H8Core.value375_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host375 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host375).trans Erdos23Certificate103R1H8Core.value375_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host375 = 694749317184000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host375).trans Erdos23Certificate103R1H8Core.value375_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host375 = -7614456950371733788492800 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host375).trans Erdos23Certificate103R1H8Core.value375_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host375 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host375).trans Erdos23Certificate103R1H8Core.value375_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host375 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host375).trans Erdos23Certificate103R1H8Core.value375_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host375 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host375).trans Erdos23Certificate103R1H8Core.value375_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host375 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host375).trans Erdos23Certificate103R1H8Core.value375_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host375 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host375).trans Erdos23Certificate103R1H8Core.value375_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host375 = 344920265227352682028800 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host375).trans Erdos23Certificate103R1H8Core.value375_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host375 = 4767995352960000000000000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host375).trans Erdos23Certificate103R1H8Core.value375_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host375 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host375).trans Erdos23Certificate103R1H8Core.value375_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host375 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host375).trans Erdos23Certificate103R1H8Core.value375_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host375 = -12824175034914375277324800 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host375).trans Erdos23Certificate103R1H8Core.value375_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host375 = 14020776317589103288339200 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host375).trans Erdos23Certificate103R1H8Core.value375_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host375 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host375).trans Erdos23Certificate103R1H8Core.value375_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host375 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host375).trans Erdos23Certificate103R1H8Core.value375_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host375 = 0 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host375).trans Erdos23Certificate103R1H8Core.value375_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host375 = -68226028960831146178560 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host375).trans Erdos23Certificate103R1H8Core.value375_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host375 = 1498132127110428129484800 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host375).trans Erdos23Certificate103R1H8Core.value375_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host375 = -58314189683256112143360 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host375).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked376 : score (matrix 8 0x1825b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host376 = matrix 8 0x1825b3 :=
    padded_eq 0x1825b3 Erdos23Certificate103R1H8Core.padding376 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host376 = 5600758572057600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host376).trans Erdos23Certificate103R1H8Core.value376_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host376 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host376).trans Erdos23Certificate103R1H8Core.value376_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host376 = 0 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host376).trans Erdos23Certificate103R1H8Core.value376_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host376 = 531414722409735232207680 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host376).trans Erdos23Certificate103R1H8Core.value376_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host376 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host376).trans Erdos23Certificate103R1H8Core.value376_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host376 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host376).trans Erdos23Certificate103R1H8Core.value376_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host376 = 30009224611895773356172800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host376).trans Erdos23Certificate103R1H8Core.value376_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host376 = -18886978342784938202380800 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host376).trans Erdos23Certificate103R1H8Core.value376_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host376 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host376).trans Erdos23Certificate103R1H8Core.value376_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host376 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host376).trans Erdos23Certificate103R1H8Core.value376_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host376 = 14788966902200982512236800 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host376).trans Erdos23Certificate103R1H8Core.value376_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host376 = -972032817681460404541440 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host376).trans Erdos23Certificate103R1H8Core.value376_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host376 = -7087672559516122690502400 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host376).trans Erdos23Certificate103R1H8Core.value376_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host376 = -19774116840828183013094400 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host376).trans Erdos23Certificate103R1H8Core.value376_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host376 = 807214184390959065993600 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host376).trans Erdos23Certificate103R1H8Core.value376_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host376 = -3734773382252579803257600 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host376).trans Erdos23Certificate103R1H8Core.value376_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host376 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host376).trans Erdos23Certificate103R1H8Core.value376_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host376 = -523645980788735354067840 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host376).trans Erdos23Certificate103R1H8Core.value376_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host376 = -1298648212162983020352000 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host376).trans Erdos23Certificate103R1H8Core.value376_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host376 = 482091728588718672268800 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host376).trans Erdos23Certificate103R1H8Core.value376_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host376 = -58197414471233649316800 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host376).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked377 : score (matrix 8 0x3825b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host377 = matrix 8 0x3825b3 :=
    padded_eq 0x3825b3 Erdos23Certificate103R1H8Core.padding377 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host377 = 3617507381414400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host377).trans Erdos23Certificate103R1H8Core.value377_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host377 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host377).trans Erdos23Certificate103R1H8Core.value377_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host377 = -130914218304000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host377).trans Erdos23Certificate103R1H8Core.value377_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host377 = 244348415674385664068160 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host377).trans Erdos23Certificate103R1H8Core.value377_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host377 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host377).trans Erdos23Certificate103R1H8Core.value377_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host377 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host377).trans Erdos23Certificate103R1H8Core.value377_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host377 = 4139825698474261928611200 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host377).trans Erdos23Certificate103R1H8Core.value377_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host377 = -4064350229952692350406400 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host377).trans Erdos23Certificate103R1H8Core.value377_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host377 = 395662044560188213094400 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host377).trans Erdos23Certificate103R1H8Core.value377_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host377 = 7376543411935122325065600 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host377).trans Erdos23Certificate103R1H8Core.value377_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host377 = -1400668228512000000000000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host377).trans Erdos23Certificate103R1H8Core.value377_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host377 = -2479436167000960759887360 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host377).trans Erdos23Certificate103R1H8Core.value377_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host377 = 7090288016944335743318400 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host377).trans Erdos23Certificate103R1H8Core.value377_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host377 = -12193808967234060553526400 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host377).trans Erdos23Certificate103R1H8Core.value377_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host377 = -1366045478031696495465600 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host377).trans Erdos23Certificate103R1H8Core.value377_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host377 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host377).trans Erdos23Certificate103R1H8Core.value377_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host377 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host377).trans Erdos23Certificate103R1H8Core.value377_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host377 = -1824242971032983741372160 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host377).trans Erdos23Certificate103R1H8Core.value377_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host377 = 808645368335487692198880 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host377).trans Erdos23Certificate103R1H8Core.value377_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host377 = -271461528025416364287360 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host377).trans Erdos23Certificate103R1H8Core.value377_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host377 = -58107450755628698588640 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host377).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked378 : score (matrix 8 0x21825b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host378 = matrix 8 0x21825b3 :=
    padded_eq 0x21825b3 Erdos23Certificate103R1H8Core.padding378 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host378 = 3214234514764800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host378).trans Erdos23Certificate103R1H8Core.value378_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host378 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host378).trans Erdos23Certificate103R1H8Core.value378_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host378 = -315948112608000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host378).trans Erdos23Certificate103R1H8Core.value378_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host378 = -908105483591415799850880 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host378).trans Erdos23Certificate103R1H8Core.value378_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host378 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host378).trans Erdos23Certificate103R1H8Core.value378_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host378 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host378).trans Erdos23Certificate103R1H8Core.value378_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host378 = 11128862213438988870316800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host378).trans Erdos23Certificate103R1H8Core.value378_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host378 = 8574591156011210606457600 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host378).trans Erdos23Certificate103R1H8Core.value378_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host378 = -9653191526605781530396800 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host378).trans Erdos23Certificate103R1H8Core.value378_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host378 = 2708736077980755073843200 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host378).trans Erdos23Certificate103R1H8Core.value378_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host378 = 3513004950408214279132800 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host378).trans Erdos23Certificate103R1H8Core.value378_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host378 = -5257869129178058594534400 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host378).trans Erdos23Certificate103R1H8Core.value378_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host378 = 2025207775636457282899200 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host378).trans Erdos23Certificate103R1H8Core.value378_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host378 = -8814839111724685328697600 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host378).trans Erdos23Certificate103R1H8Core.value378_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host378 = 1451877590094122060524800 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host378).trans Erdos23Certificate103R1H8Core.value378_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host378 = -4025733413415935513385600 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host378).trans Erdos23Certificate103R1H8Core.value378_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host378 = 47270919981916485388800 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host378).trans Erdos23Certificate103R1H8Core.value378_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host378 = -148414621229928425949120 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host378).trans Erdos23Certificate103R1H8Core.value378_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host378 = -2760753412901205484548480 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host378).trans Erdos23Certificate103R1H8Core.value378_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host378 = -837075671596842538139520 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host378).trans Erdos23Certificate103R1H8Core.value378_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host378 = -58145284535388556939200 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host378).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked379 : score (matrix 8 0x61825b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host379 = matrix 8 0x61825b3 :=
    padded_eq 0x61825b3 Erdos23Certificate103R1H8Core.padding379 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host379 = 731142567014400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host379).trans Erdos23Certificate103R1H8Core.value379_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host379 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host379).trans Erdos23Certificate103R1H8Core.value379_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host379 = -1205419755456000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host379).trans Erdos23Certificate103R1H8Core.value379_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host379 = -2347625689592566831909440 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host379).trans Erdos23Certificate103R1H8Core.value379_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host379 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host379).trans Erdos23Certificate103R1H8Core.value379_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host379 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host379).trans Erdos23Certificate103R1H8Core.value379_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host379 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host379).trans Erdos23Certificate103R1H8Core.value379_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host379 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host379).trans Erdos23Certificate103R1H8Core.value379_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host379 = -22218621642478015705958400 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host379).trans Erdos23Certificate103R1H8Core.value379_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host379 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host379).trans Erdos23Certificate103R1H8Core.value379_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host379 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host379).trans Erdos23Certificate103R1H8Core.value379_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host379 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host379).trans Erdos23Certificate103R1H8Core.value379_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host379 = 41542682518787376749875200 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host379).trans Erdos23Certificate103R1H8Core.value379_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host379 = -11898574361564629116672000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host379).trans Erdos23Certificate103R1H8Core.value379_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host379 = 1612409597498204585452800 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host379).trans Erdos23Certificate103R1H8Core.value379_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host379 = -3916783855241126992281600 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host379).trans Erdos23Certificate103R1H8Core.value379_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host379 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host379).trans Erdos23Certificate103R1H8Core.value379_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host379 = 167438572117262479918080 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host379).trans Erdos23Certificate103R1H8Core.value379_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host379 = -2524727076389955760300800 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host379).trans Erdos23Certificate103R1H8Core.value379_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host379 = 0 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host379).trans Erdos23Certificate103R1H8Core.value379_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host379 = -58079125305050591876160 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host379).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked380 : score (matrix 8 0x81825b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host380 = matrix 8 0x81825b3 :=
    padded_eq 0x81825b3 Erdos23Certificate103R1H8Core.padding380 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host380 = 557994925209600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host380).trans Erdos23Certificate103R1H8Core.value380_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host380 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host380).trans Erdos23Certificate103R1H8Core.value380_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host380 = -194898412800000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host380).trans Erdos23Certificate103R1H8Core.value380_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host380 = -2069768293910264767792320 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host380).trans Erdos23Certificate103R1H8Core.value380_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host380 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host380).trans Erdos23Certificate103R1H8Core.value380_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host380 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host380).trans Erdos23Certificate103R1H8Core.value380_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host380 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host380).trans Erdos23Certificate103R1H8Core.value380_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host380 = -7557032893084325375961600 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host380).trans Erdos23Certificate103R1H8Core.value380_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host380 = 1208192847119098010553600 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host380).trans Erdos23Certificate103R1H8Core.value380_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host380 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host380).trans Erdos23Certificate103R1H8Core.value380_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host380 = 16955533649210817300883200 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host380).trans Erdos23Certificate103R1H8Core.value380_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host380 = 7781919708434073912115200 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host380).trans Erdos23Certificate103R1H8Core.value380_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host380 = 4615501144505888949292800 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host380).trans Erdos23Certificate103R1H8Core.value380_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host380 = -27417430770204293893094400 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host380).trans Erdos23Certificate103R1H8Core.value380_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host380 = 6132452233286959065993600 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host380).trans Erdos23Certificate103R1H8Core.value380_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host380 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host380).trans Erdos23Certificate103R1H8Core.value380_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host380 = -2905753679011047217536000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host380).trans Erdos23Certificate103R1H8Core.value380_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host380 = 2043523433748015406571520 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host380).trans Erdos23Certificate103R1H8Core.value380_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host380 = -314729404352819611841280 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host380).trans Erdos23Certificate103R1H8Core.value380_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host380 = 1106272185434598889777920 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host380).trans Erdos23Certificate103R1H8Core.value380_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host380 = -58223326413699331037760 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host380).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked381 : score (matrix 8 0x83825b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host381 = matrix 8 0x83825b3 :=
    padded_eq 0x83825b3 Erdos23Certificate103R1H8Core.padding381 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host381 = -751003075008000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host381).trans Erdos23Certificate103R1H8Core.value381_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host381 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host381).trans Erdos23Certificate103R1H8Core.value381_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host381 = -179185139808000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host381).trans Erdos23Certificate103R1H8Core.value381_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host381 = -2356834600645614335931840 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host381).trans Erdos23Certificate103R1H8Core.value381_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host381 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host381).trans Erdos23Certificate103R1H8Core.value381_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host381 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host381).trans Erdos23Certificate103R1H8Core.value381_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host381 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host381).trans Erdos23Certificate103R1H8Core.value381_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host381 = -2645799212965463678102400 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host381).trans Erdos23Certificate103R1H8Core.value381_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host381 = -1189746554699870688254400 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host381).trans Erdos23Certificate103R1H8Core.value381_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host381 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host381).trans Erdos23Certificate103R1H8Core.value381_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host381 = -2087312512320000000000000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host381).trans Erdos23Certificate103R1H8Core.value381_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host381 = 5855959731456000016300800 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host381).trans Erdos23Certificate103R1H8Core.value381_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host381 = -3342058958333462242147200 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host381).trans Erdos23Certificate103R1H8Core.value381_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host381 = 2527960938400836743760000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host381).trans Erdos23Certificate103R1H8Core.value381_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host381 = 3115239310257880115088000 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host381).trans Erdos23Certificate103R1H8Core.value381_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host381 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host381).trans Erdos23Certificate103R1H8Core.value381_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host381 = -1096901544789637845235200 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host381).trans Erdos23Certificate103R1H8Core.value381_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host381 = 456577566659627604650880 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host381).trans Erdos23Certificate103R1H8Core.value381_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host381 = -684750103549257582090240 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host381).trans Erdos23Certificate103R1H8Core.value381_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host381 = 2319691683793614380015040 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host381).trans Erdos23Certificate103R1H8Core.value381_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host381 = -58162471551347511946560 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host381).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked382 : score (matrix 8 0x65b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host382 = matrix 8 0x65b3 :=
    padded_eq 0x65b3 Erdos23Certificate103R1H8Core.padding382 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host382 = 10877168923084800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host382).trans Erdos23Certificate103R1H8Core.value382_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host382 = 567661953024000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host382).trans Erdos23Certificate103R1H8Core.value382_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host382 = 0 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host382).trans Erdos23Certificate103R1H8Core.value382_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host382 = 9745886107737378977114880 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host382).trans Erdos23Certificate103R1H8Core.value382_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host382 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host382).trans Erdos23Certificate103R1H8Core.value382_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host382 = 6600806646287153324774400 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host382).trans Erdos23Certificate103R1H8Core.value382_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host382 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host382).trans Erdos23Certificate103R1H8Core.value382_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host382 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host382).trans Erdos23Certificate103R1H8Core.value382_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host382 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host382).trans Erdos23Certificate103R1H8Core.value382_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host382 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host382).trans Erdos23Certificate103R1H8Core.value382_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host382 = -12111386659697404476403200 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host382).trans Erdos23Certificate103R1H8Core.value382_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host382 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host382).trans Erdos23Certificate103R1H8Core.value382_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host382 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host382).trans Erdos23Certificate103R1H8Core.value382_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host382 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host382).trans Erdos23Certificate103R1H8Core.value382_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host382 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host382).trans Erdos23Certificate103R1H8Core.value382_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host382 = -39839131036344525770361600 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host382).trans Erdos23Certificate103R1H8Core.value382_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host382 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host382).trans Erdos23Certificate103R1H8Core.value382_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host382 = 0 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host382).trans Erdos23Certificate103R1H8Core.value382_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host382 = 10495642385646145121040000 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host382).trans Erdos23Certificate103R1H8Core.value382_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host382 = 13605186549722370596663040 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host382).trans Erdos23Certificate103R1H8Core.value382_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host382 = -58165130540082227172480 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host382).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked383 : score (matrix 8 0x80065b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host383 = matrix 8 0x80065b3 :=
    padded_eq 0x80065b3 Erdos23Certificate103R1H8Core.padding383 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host383 = 4764956409907200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host383).trans Erdos23Certificate103R1H8Core.value383_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host383 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host383).trans Erdos23Certificate103R1H8Core.value383_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host383 = -5262257145600000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host383).trans Erdos23Certificate103R1H8Core.value383_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host383 = 1942337058777378977114880 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host383).trans Erdos23Certificate103R1H8Core.value383_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host383 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host383).trans Erdos23Certificate103R1H8Core.value383_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host383 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host383).trans Erdos23Certificate103R1H8Core.value383_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host383 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host383).trans Erdos23Certificate103R1H8Core.value383_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host383 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host383).trans Erdos23Certificate103R1H8Core.value383_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host383 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host383).trans Erdos23Certificate103R1H8Core.value383_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host383 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host383).trans Erdos23Certificate103R1H8Core.value383_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host383 = -28434661495655381676979200 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host383).trans Erdos23Certificate103R1H8Core.value383_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host383 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host383).trans Erdos23Certificate103R1H8Core.value383_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host383 = -23120712395748272853273600 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host383).trans Erdos23Certificate103R1H8Core.value383_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host383 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host383).trans Erdos23Certificate103R1H8Core.value383_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host383 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host383).trans Erdos23Certificate103R1H8Core.value383_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host383 = 36341870677052108138726400 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host383).trans Erdos23Certificate103R1H8Core.value383_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host383 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host383).trans Erdos23Certificate103R1H8Core.value383_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host383 = 0 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host383).trans Erdos23Certificate103R1H8Core.value383_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host383 = -526964411829200526604800 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host383).trans Erdos23Certificate103R1H8Core.value383_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host383 = 2269192458702409844751360 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host383).trans Erdos23Certificate103R1H8Core.value383_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host383 = -12026238844393758096264960 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host383).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked384 : score (matrix 8 0xe5b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host384 = matrix 8 0xe5b3 :=
    padded_eq 0xe5b3 Erdos23Certificate103R1H8Core.padding384 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host384 = 10271109050841600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host384).trans Erdos23Certificate103R1H8Core.value384_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host384 = 239826173952000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host384).trans Erdos23Certificate103R1H8Core.value384_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host384 = 525515509152000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host384).trans Erdos23Certificate103R1H8Core.value384_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host384 = 7646791699960502128795200 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host384).trans Erdos23Certificate103R1H8Core.value384_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host384 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host384).trans Erdos23Certificate103R1H8Core.value384_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host384 = 306011528157174840979200 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host384).trans Erdos23Certificate103R1H8Core.value384_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host384 = 21123556708010094665798400 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host384).trans Erdos23Certificate103R1H8Core.value384_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host384 = -9084953861503818834873600 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host384).trans Erdos23Certificate103R1H8Core.value384_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host384 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host384).trans Erdos23Certificate103R1H8Core.value384_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host384 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host384).trans Erdos23Certificate103R1H8Core.value384_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host384 = -8292200258238493978310400 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host384).trans Erdos23Certificate103R1H8Core.value384_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host384 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host384).trans Erdos23Certificate103R1H8Core.value384_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host384 = -14104411313620379300035200 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host384).trans Erdos23Certificate103R1H8Core.value384_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host384 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host384).trans Erdos23Certificate103R1H8Core.value384_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host384 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host384).trans Erdos23Certificate103R1H8Core.value384_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host384 = -12972527262521895613420800 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host384).trans Erdos23Certificate103R1H8Core.value384_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host384 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host384).trans Erdos23Certificate103R1H8Core.value384_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host384 = 1994303531251975556324160 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host384).trans Erdos23Certificate103R1H8Core.value384_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host384 = -689633993746452945009600 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host384).trans Erdos23Certificate103R1H8Core.value384_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host384 = 2978443689146322744552960 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host384).trans Erdos23Certificate103R1H8Core.value384_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host384 = -58168799159370735199680 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host384).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked385 : score (matrix 8 0x20e5b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host385 = matrix 8 0x20e5b3 :=
    padded_eq 0x20e5b3 Erdos23Certificate103R1H8Core.padding385 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host385 = 7946405988249600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host385).trans Erdos23Certificate103R1H8Core.value385_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host385 = 195821371392000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host385).trans Erdos23Certificate103R1H8Core.value385_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host385 = -697718331360000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host385).trans Erdos23Certificate103R1H8Core.value385_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host385 = 5648771556345481507602240 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host385).trans Erdos23Certificate103R1H8Core.value385_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host385 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host385).trans Erdos23Certificate103R1H8Core.value385_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host385 = -94419644277755274163200 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host385).trans Erdos23Certificate103R1H8Core.value385_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host385 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host385).trans Erdos23Certificate103R1H8Core.value385_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host385 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host385).trans Erdos23Certificate103R1H8Core.value385_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host385 = 12394931369312155981593600 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host385).trans Erdos23Certificate103R1H8Core.value385_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host385 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host385).trans Erdos23Certificate103R1H8Core.value385_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host385 = 415686562519879050739200 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host385).trans Erdos23Certificate103R1H8Core.value385_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host385 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host385).trans Erdos23Certificate103R1H8Core.value385_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host385 = -25149643957030184875468800 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host385).trans Erdos23Certificate103R1H8Core.value385_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host385 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host385).trans Erdos23Certificate103R1H8Core.value385_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host385 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host385).trans Erdos23Certificate103R1H8Core.value385_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host385 = 221024910687557837673600 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host385).trans Erdos23Certificate103R1H8Core.value385_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host385 = -674030241446400000000000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host385).trans Erdos23Certificate103R1H8Core.value385_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host385 = 6958362398585340962568960 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host385).trans Erdos23Certificate103R1H8Core.value385_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host385 = -4513754611720525869547200 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host385).trans Erdos23Certificate103R1H8Core.value385_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host385 = -2709600889369301931567360 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host385).trans Erdos23Certificate103R1H8Core.value385_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host385 = -58163518112152610568960 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host385).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked386 : score (matrix 8 0x40e5b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host386 = matrix 8 0x40e5b3 :=
    padded_eq 0x40e5b3 Erdos23Certificate103R1H8Core.padding386 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host386 = 9675803794867200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host386).trans Erdos23Certificate103R1H8Core.value386_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host386 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host386).trans Erdos23Certificate103R1H8Core.value386_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host386 = 932270451264000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host386).trans Erdos23Certificate103R1H8Core.value386_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host386 = 5577189538891025685079680 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host386).trans Erdos23Certificate103R1H8Core.value386_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host386 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host386).trans Erdos23Certificate103R1H8Core.value386_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host386 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host386).trans Erdos23Certificate103R1H8Core.value386_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host386 = 25733717614751377420108800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host386).trans Erdos23Certificate103R1H8Core.value386_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host386 = -2165417504863799656089600 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host386).trans Erdos23Certificate103R1H8Core.value386_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host386 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host386).trans Erdos23Certificate103R1H8Core.value386_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host386 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host386).trans Erdos23Certificate103R1H8Core.value386_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host386 = -507974080078719773337600 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host386).trans Erdos23Certificate103R1H8Core.value386_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host386 = -13875242988330238778035200 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host386).trans Erdos23Certificate103R1H8Core.value386_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host386 = -17390257734089084558918400 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host386).trans Erdos23Certificate103R1H8Core.value386_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host386 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host386).trans Erdos23Certificate103R1H8Core.value386_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host386 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host386).trans Erdos23Certificate103R1H8Core.value386_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host386 = -4604419920210056831404800 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host386).trans Erdos23Certificate103R1H8Core.value386_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host386 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host386).trans Erdos23Certificate103R1H8Core.value386_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host386 = 1357542300105198559342080 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host386).trans Erdos23Certificate103R1H8Core.value386_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host386 = -1408513814391601400121600 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host386).trans Erdos23Certificate103R1H8Core.value386_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host386 = -3382901044335029940362880 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host386).trans Erdos23Certificate103R1H8Core.value386_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host386 = -58203386419729273739520 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host386).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked387 : score (matrix 8 0x100e5b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host387 = matrix 8 0x100e5b3 :=
    padded_eq 0x100e5b3 Erdos23Certificate103R1H8Core.padding387 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host387 = 5671861788211200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host387).trans Erdos23Certificate103R1H8Core.value387_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host387 = 195821371392000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host387).trans Erdos23Certificate103R1H8Core.value387_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host387 = -169511402592000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host387).trans Erdos23Certificate103R1H8Core.value387_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host387 = 5599903045982936096758560 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host387).trans Erdos23Certificate103R1H8Core.value387_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host387 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host387).trans Erdos23Certificate103R1H8Core.value387_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host387 = 1420247591838462657657600 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host387).trans Erdos23Certificate103R1H8Core.value387_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host387 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host387).trans Erdos23Certificate103R1H8Core.value387_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host387 = -13134513139161207739372800 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host387).trans Erdos23Certificate103R1H8Core.value387_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host387 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host387).trans Erdos23Certificate103R1H8Core.value387_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host387 = 15882571858705340587891200 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host387).trans Erdos23Certificate103R1H8Core.value387_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host387 = -5180921721644320942848000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host387).trans Erdos23Certificate103R1H8Core.value387_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host387 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host387).trans Erdos23Certificate103R1H8Core.value387_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host387 = -15632581917219169666867200 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host387).trans Erdos23Certificate103R1H8Core.value387_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host387 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host387).trans Erdos23Certificate103R1H8Core.value387_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host387 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host387).trans Erdos23Certificate103R1H8Core.value387_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host387 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host387).trans Erdos23Certificate103R1H8Core.value387_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host387 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host387).trans Erdos23Certificate103R1H8Core.value387_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host387 = 6621207225801175459008000 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host387).trans Erdos23Certificate103R1H8Core.value387_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host387 = 1016412183422267036169600 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host387).trans Erdos23Certificate103R1H8Core.value387_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host387 = -2348689095047499440085120 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host387).trans Erdos23Certificate103R1H8Core.value387_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host387 = -58192210310815951688160 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host387).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked388 : score (matrix 8 0x800e5b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host388 = matrix 8 0x800e5b3 :=
    padded_eq 0x800e5b3 Erdos23Certificate103R1H8Core.padding388 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host388 = 4118135301043200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host388).trans Erdos23Certificate103R1H8Core.value388_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host388 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host388).trans Erdos23Certificate103R1H8Core.value388_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host388 = -2457340966368000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host388).trans Erdos23Certificate103R1H8Core.value388_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host388 = -156757348999497871204800 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host388).trans Erdos23Certificate103R1H8Core.value388_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host388 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host388).trans Erdos23Certificate103R1H8Core.value388_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host388 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host388).trans Erdos23Certificate103R1H8Core.value388_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host388 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host388).trans Erdos23Certificate103R1H8Core.value388_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host388 = -588466559031400618848000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host388).trans Erdos23Certificate103R1H8Core.value388_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host388 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host388).trans Erdos23Certificate103R1H8Core.value388_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host388 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host388).trans Erdos23Certificate103R1H8Core.value388_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host388 = -5148593212741992933062400 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host388).trans Erdos23Certificate103R1H8Core.value388_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host388 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host388).trans Erdos23Certificate103R1H8Core.value388_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host388 = -3280609698575567448988800 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host388).trans Erdos23Certificate103R1H8Core.value388_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host388 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host388).trans Erdos23Certificate103R1H8Core.value388_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host388 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host388).trans Erdos23Certificate103R1H8Core.value388_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host388 = -5151344832421258076697600 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host388).trans Erdos23Certificate103R1H8Core.value388_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host388 = 8398378986437358816998400 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host388).trans Erdos23Certificate103R1H8Core.value388_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host388 = 1801108094185369413471360 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host388).trans Erdos23Certificate103R1H8Core.value388_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host388 = 704106972793081976106240 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host388).trans Erdos23Certificate103R1H8Core.value388_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host388 = 1703057872335623335815360 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host388).trans Erdos23Certificate103R1H8Core.value388_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host388 = -58325391343083406410240 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host388).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked389 : score (matrix 8 0x840e5b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host389 = matrix 8 0x840e5b3 :=
    padded_eq 0x840e5b3 Erdos23Certificate103R1H8Core.padding389 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host389 = 2526547993344000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host389).trans Erdos23Certificate103R1H8Core.value389_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host389 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host389).trans Erdos23Certificate103R1H8Core.value389_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host389 = -615745142976000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host389).trans Erdos23Certificate103R1H8Core.value389_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host389 = -2226359510068974314920320 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host389).trans Erdos23Certificate103R1H8Core.value389_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host389 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host389).trans Erdos23Certificate103R1H8Core.value389_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host389 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host389).trans Erdos23Certificate103R1H8Core.value389_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host389 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host389).trans Erdos23Certificate103R1H8Core.value389_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host389 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host389).trans Erdos23Certificate103R1H8Core.value389_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host389 = 2302694262387055724428800 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host389).trans Erdos23Certificate103R1H8Core.value389_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host389 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host389).trans Erdos23Certificate103R1H8Core.value389_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host389 = -3436653756178006889587200 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host389).trans Erdos23Certificate103R1H8Core.value389_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host389 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host389).trans Erdos23Certificate103R1H8Core.value389_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host389 = -26643537855622740474144000 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host389).trans Erdos23Certificate103R1H8Core.value389_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host389 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host389).trans Erdos23Certificate103R1H8Core.value389_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host389 = 16320972765887387641036800 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host389).trans Erdos23Certificate103R1H8Core.value389_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host389 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host389).trans Erdos23Certificate103R1H8Core.value389_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host389 = 15260122400811542156620800 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host389).trans Erdos23Certificate103R1H8Core.value389_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host389 = -378250611129000430329600 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host389).trans Erdos23Certificate103R1H8Core.value389_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host389 = -782370641711873110318080 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host389).trans Erdos23Certificate103R1H8Core.value389_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host389 = -2385680881912786834187520 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host389).trans Erdos23Certificate103R1H8Core.value389_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host389 = -58260977169396531400320 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host389).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checkedWindow375 (i : Fin 15) :
    score (matrix 8 (FlagHosts8.masks8[375 + i.val]?.getD 0)) < 0 := by
  fin_cases i
  · exact checked375
  · exact checked376
  · exact checked377
  · exact checked378
  · exact checked379
  · exact checked380
  · exact checked381
  · exact checked382
  · exact checked383
  · exact checked384
  · exact checked385
  · exact checked386
  · exact checked387
  · exact checked388
  · exact checked389
end Erdos23Certificate103R1H8
