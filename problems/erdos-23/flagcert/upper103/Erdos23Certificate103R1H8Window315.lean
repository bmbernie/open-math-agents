import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8CoreHost315
import Erdos23Certificate103R1H8CoreHost316
import Erdos23Certificate103R1H8CoreHost317
import Erdos23Certificate103R1H8CoreHost318
import Erdos23Certificate103R1H8CoreTaggedHost319
import Erdos23Certificate103R1H8CoreHost320
import Erdos23Certificate103R1H8CoreTaggedHost321
import Erdos23Certificate103R1H8CoreTaggedHost322
import Erdos23Certificate103R1H8CoreTaggedHost323
import Erdos23Certificate103R1H8CoreTaggedHost324
import Erdos23Certificate103R1H8CoreHost325
import Erdos23Certificate103R1H8CoreTaggedHost326
import Erdos23Certificate103R1H8CoreTaggedHost327
import Erdos23Certificate103R1H8CoreTaggedHost328
import Erdos23Certificate103R1H8CoreTaggedHost329

namespace Erdos23Certificate103R1H8
open Erdos23Enumeration
set_option maxHeartbeats 400000
set_option maxRecDepth 12000

theorem checked315 : score (matrix 8 0x9b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host315 = matrix 8 0x9b3 :=
    padded_eq 0x9b3 Erdos23Certificate103R1H8Core.padding315 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host315 = -4561858498406400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host315).trans Erdos23Certificate103R1H8Core.value315_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host315 = -387242262528000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host315).trans Erdos23Certificate103R1H8Core.value315_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host315 = 703656359712000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host315).trans Erdos23Certificate103R1H8Core.value315_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host315 = 1913435256853805964906720 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host315).trans Erdos23Certificate103R1H8Core.value315_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host315 = -1416395259936000000000000 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host315).trans Erdos23Certificate103R1H8Core.value315_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host315 = -10944252474888964702838400 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host315).trans Erdos23Certificate103R1H8Core.value315_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host315 = 6044741628516402823987200 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host315).trans Erdos23Certificate103R1H8Core.value315_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host315 = -450346078976288784307200 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host315).trans Erdos23Certificate103R1H8Core.value315_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host315 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host315).trans Erdos23Certificate103R1H8Core.value315_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host315 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host315).trans Erdos23Certificate103R1H8Core.value315_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host315 = -1539627862262639355187200 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host315).trans Erdos23Certificate103R1H8Core.value315_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host315 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host315).trans Erdos23Certificate103R1H8Core.value315_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host315 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host315).trans Erdos23Certificate103R1H8Core.value315_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host315 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host315).trans Erdos23Certificate103R1H8Core.value315_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host315 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host315).trans Erdos23Certificate103R1H8Core.value315_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host315 = 2499146006813967157660800 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host315).trans Erdos23Certificate103R1H8Core.value315_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host315 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host315).trans Erdos23Certificate103R1H8Core.value315_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host315 = 1223715634604401312788480 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host315).trans Erdos23Certificate103R1H8Core.value315_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host315 = 3586156387515668781648000 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host315).trans Erdos23Certificate103R1H8Core.value315_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host315 = 3270612585038966426994240 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host315).trans Erdos23Certificate103R1H8Core.value315_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host315 = -58258577943080374347360 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host315).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked316 : score (matrix 8 0x109b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host316 = matrix 8 0x109b3 :=
    padded_eq 0x109b3 Erdos23Certificate103R1H8Core.padding316 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host316 = 855461803968000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host316).trans Erdos23Certificate103R1H8Core.value316_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host316 = -1025311899648000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host316).trans Erdos23Certificate103R1H8Core.value316_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host316 = 1707183151200000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host316).trans Erdos23Certificate103R1H8Core.value316_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host316 = 1722939820342496660577120 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host316).trans Erdos23Certificate103R1H8Core.value316_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host316 = -1424192132160000000000000 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host316).trans Erdos23Certificate103R1H8Core.value316_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host316 = -3926900496410044460784000 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host316).trans Erdos23Certificate103R1H8Core.value316_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host316 = 4234589592315882565075200 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host316).trans Erdos23Certificate103R1H8Core.value316_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host316 = -3592739222207724878323200 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host316).trans Erdos23Certificate103R1H8Core.value316_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host316 = 1461325781391334211347200 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host316).trans Erdos23Certificate103R1H8Core.value316_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host316 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host316).trans Erdos23Certificate103R1H8Core.value316_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host316 = 422882616383048914387200 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host316).trans Erdos23Certificate103R1H8Core.value316_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host316 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host316).trans Erdos23Certificate103R1H8Core.value316_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host316 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host316).trans Erdos23Certificate103R1H8Core.value316_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host316 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host316).trans Erdos23Certificate103R1H8Core.value316_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host316 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host316).trans Erdos23Certificate103R1H8Core.value316_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host316 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host316).trans Erdos23Certificate103R1H8Core.value316_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host316 = -873498214195200000000000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host316).trans Erdos23Certificate103R1H8Core.value316_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host316 = 1007025069198487567518720 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host316).trans Erdos23Certificate103R1H8Core.value316_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host316 = -716998431809405143252800 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host316).trans Erdos23Certificate103R1H8Core.value316_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host316 = 89950347656057742161280 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host316).trans Erdos23Certificate103R1H8Core.value316_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host316 = -58282213975066821293280 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host316).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked317 : score (matrix 8 0x4109b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host317 = matrix 8 0x4109b3 :=
    padded_eq 0x4109b3 Erdos23Certificate103R1H8Core.padding317 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host317 = 7297493251161600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host317).trans Erdos23Certificate103R1H8Core.value317_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host317 = -1663381536768000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host317).trans Erdos23Certificate103R1H8Core.value317_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host317 = 1202450741280000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host317).trans Erdos23Certificate103R1H8Core.value317_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host317 = 1581312894193732767091200 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host317).trans Erdos23Certificate103R1H8Core.value317_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host317 = -1431989004384000000000000 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host317).trans Erdos23Certificate103R1H8Core.value317_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host317 = -10322184321324554923094400 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host317).trans Erdos23Certificate103R1H8Core.value317_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host317 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host317).trans Erdos23Certificate103R1H8Core.value317_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host317 = -2334367910890056621600000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host317).trans Erdos23Certificate103R1H8Core.value317_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host317 = 5174822124418233486643200 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host317).trans Erdos23Certificate103R1H8Core.value317_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host317 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host317).trans Erdos23Certificate103R1H8Core.value317_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host317 = 4293719744832000000000000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host317).trans Erdos23Certificate103R1H8Core.value317_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host317 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host317).trans Erdos23Certificate103R1H8Core.value317_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host317 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host317).trans Erdos23Certificate103R1H8Core.value317_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host317 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host317).trans Erdos23Certificate103R1H8Core.value317_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host317 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host317).trans Erdos23Certificate103R1H8Core.value317_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host317 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host317).trans Erdos23Certificate103R1H8Core.value317_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host317 = -2049501721190400000000000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host317).trans Erdos23Certificate103R1H8Core.value317_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host317 = 3217465870984543591108800 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host317).trans Erdos23Certificate103R1H8Core.value317_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host317 = -4013661347361590482209600 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host317).trans Erdos23Certificate103R1H8Core.value317_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host317 = -1010351909474879626301760 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host317).trans Erdos23Certificate103R1H8Core.value317_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host317 = -58173124523371808362560 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host317).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked318 : score (matrix 8 0x8109b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host318 = matrix 8 0x8109b3 :=
    padded_eq 0x8109b3 Erdos23Certificate103R1H8Core.padding318 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host318 = 168074377689600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host318).trans Erdos23Certificate103R1H8Core.value318_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host318 = -1663381536768000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host318).trans Erdos23Certificate103R1H8Core.value318_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host318 = -1245601723968000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host318).trans Erdos23Certificate103R1H8Core.value318_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host318 = 1581312894193732767091200 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host318).trans Erdos23Certificate103R1H8Core.value318_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host318 = -1431989004384000000000000 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host318).trans Erdos23Certificate103R1H8Core.value318_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host318 = -6782345522284342785148800 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host318).trans Erdos23Certificate103R1H8Core.value318_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host318 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host318).trans Erdos23Certificate103R1H8Core.value318_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host318 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host318).trans Erdos23Certificate103R1H8Core.value318_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host318 = 1589199193846106043955200 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host318).trans Erdos23Certificate103R1H8Core.value318_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host318 = 654028812174167513222400 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host318).trans Erdos23Certificate103R1H8Core.value318_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host318 = 3814173582912000000000000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host318).trans Erdos23Certificate103R1H8Core.value318_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host318 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host318).trans Erdos23Certificate103R1H8Core.value318_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host318 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host318).trans Erdos23Certificate103R1H8Core.value318_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host318 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host318).trans Erdos23Certificate103R1H8Core.value318_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host318 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host318).trans Erdos23Certificate103R1H8Core.value318_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host318 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host318).trans Erdos23Certificate103R1H8Core.value318_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host318 = 5002437109366039056537600 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host318).trans Erdos23Certificate103R1H8Core.value318_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host318 = 256106922554819538020160 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host318).trans Erdos23Certificate103R1H8Core.value318_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host318 = -889351822400678073656640 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host318).trans Erdos23Certificate103R1H8Core.value318_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host318 = -1110942463810584681564480 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host318).trans Erdos23Certificate103R1H8Core.value318_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host318 = -58279180879140621543360 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host318).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked319 : score (matrix 8 0x40109b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host319 = matrix 8 0x40109b3 :=
    padded_eq 0x40109b3 Erdos23Certificate103R1H8Core.padding319 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host319 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags319_4, Erdos23Certificate103R1H8Core.tagsOK319_4, Erdos23Certificate103R1H8Core.tagLabelsOK319_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host319 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags319_5, Erdos23Certificate103R1H8Core.tagsOK319_5, Erdos23Certificate103R1H8Core.tagLabelsOK319_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host319 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags319_6, Erdos23Certificate103R1H8Core.tagsOK319_6, Erdos23Certificate103R1H8Core.tagLabelsOK319_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host319 = 5540417249932800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host319).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host319 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged319_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host319 = 193621131264000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host319).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host319 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged319_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host319 = 524495063232000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host319).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host319 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged319_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host319 = 422348312182496660577120 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host319).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host319 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged319_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host319 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host319).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host319 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged319_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host319 = -2224022615633556655776000 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host319).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host319 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged319_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host319 = -17463400570590986035843200 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host319).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host319 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged319_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host319 = -1087059854428650794217600 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host319).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host319 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged319_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host319 = 1206144583860533187974400 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host319).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host319 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged319_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host319 = 20625653654050122280857600 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host319).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host319 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged319_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host319 = -1753763565070206890726400 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host319).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host319 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged319_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host319 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host319).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host319 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged319_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host319 = -3794415643148833005004800 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host319).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host319 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged319_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host319 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host319).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host319 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged319_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host319 = -437553612833183513265600 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host319).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host319 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged319_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host319 = 115303121853509762553600 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host319).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host319 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged319_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host319 = -641282983027200000000000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host319).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host319 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged319_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host319 = 665036313439424160812160 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host319).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host319 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged319_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host319 = -742210238530143556233120 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host319).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host319 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged319_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host319 = -1207562769090840252181440 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host319).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host319 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged319_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host319 = -58252422538714650473280 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host319).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked320 : score (matrix 8 0x209b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host320 = matrix 8 0x209b3 :=
    padded_eq 0x209b3 Erdos23Certificate103R1H8Core.padding320 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host320 = -2420464036608000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host320).trans Erdos23Certificate103R1H8Core.value320_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host320 = -1025311899648000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host320).trans Erdos23Certificate103R1H8Core.value320_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host320 = 141737599008000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host320).trans Erdos23Certificate103R1H8Core.value320_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host320 = 1722939820342496660577120 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host320).trans Erdos23Certificate103R1H8Core.value320_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host320 = -1424192132160000000000000 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host320).trans Erdos23Certificate103R1H8Core.value320_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host320 = -14721508818698254716038400 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host320).trans Erdos23Certificate103R1H8Core.value320_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host320 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host320).trans Erdos23Certificate103R1H8Core.value320_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host320 = 13171276155330410743353600 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host320).trans Erdos23Certificate103R1H8Core.value320_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host320 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host320).trans Erdos23Certificate103R1H8Core.value320_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host320 = 294083053056000000000000 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host320).trans Erdos23Certificate103R1H8Core.value320_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host320 = 1477884172607048914387200 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host320).trans Erdos23Certificate103R1H8Core.value320_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host320 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host320).trans Erdos23Certificate103R1H8Core.value320_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host320 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host320).trans Erdos23Certificate103R1H8Core.value320_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host320 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host320).trans Erdos23Certificate103R1H8Core.value320_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host320 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host320).trans Erdos23Certificate103R1H8Core.value320_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host320 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host320).trans Erdos23Certificate103R1H8Core.value320_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host320 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host320).trans Erdos23Certificate103R1H8Core.value320_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host320 = 0 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host320).trans Erdos23Certificate103R1H8Core.value320_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host320 = 2540017240934035961001600 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host320).trans Erdos23Certificate103R1H8Core.value320_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host320 = 185313389942630733406080 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host320).trans Erdos23Certificate103R1H8Core.value320_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host320 = -58225455893631703312800 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host320).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked321 : score (matrix 8 0x40209b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host321 = matrix 8 0x40209b3 :=
    padded_eq 0x40209b3 Erdos23Certificate103R1H8Core.padding321 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host321 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags321_4, Erdos23Certificate103R1H8Core.tagsOK321_4, Erdos23Certificate103R1H8Core.tagLabelsOK321_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host321 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags321_5, Erdos23Certificate103R1H8Core.tagsOK321_5, Erdos23Certificate103R1H8Core.tagLabelsOK321_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host321 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags321_6, Erdos23Certificate103R1H8Core.tagsOK321_6, Erdos23Certificate103R1H8Core.tagLabelsOK321_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host321 = 2235228451315200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host321).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host321 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged321_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host321 = 193621131264000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host321).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host321 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged321_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host321 = -782927073216000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host321).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host321 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged321_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host321 = 422348312182496660577120 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host321).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host321 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged321_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host321 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host321).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host321 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged321_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host321 = 1270021245676531144358400 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host321).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host321 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged321_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host321 = -9984881713298314345689600 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host321).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host321 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged321_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host321 = -594976672320187379068800 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host321).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host321 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged321_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host321 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host321).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host321 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged321_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host321 = 265884842077165083340800 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host321).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host321 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged321_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host321 = 14243414270619763326412800 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host321).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host321 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged321_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host321 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host321).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host321 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged321_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host321 = -4747760628552878362416000 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host321).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host321 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged321_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host321 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host321).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host321 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged321_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host321 = -198041884730022630175200 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host321).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host321 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged321_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host321 = -1533378384364674628425600 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host321).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host321 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged321_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host321 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host321).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host321 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged321_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host321 = -155543454674113572395520 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host321).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host321 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged321_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host321 = 71076670781017279459680 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host321).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host321 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged321_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host321 = -762422458566880820458560 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host321).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host321 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged321_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host321 = -58337345806898244480480 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host321).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked322 : score (matrix 8 0x1009b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host322 = matrix 8 0x1009b3 :=
    padded_eq 0x1009b3 Erdos23Certificate103R1H8Core.padding322 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host322 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags322_4, Erdos23Certificate103R1H8Core.tagsOK322_4, Erdos23Certificate103R1H8Core.tagLabelsOK322_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host322 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags322_5, Erdos23Certificate103R1H8Core.tagsOK322_5, Erdos23Certificate103R1H8Core.tagLabelsOK322_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host322 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags322_6, Erdos23Certificate103R1H8Core.tagsOK322_6, Erdos23Certificate103R1H8Core.tagLabelsOK322_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host322 = 1373233755686400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host322).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host322 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged322_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host322 = 281630736384000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host322).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host322 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged322_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host322 = 1143956577024000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host322).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host322 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged322_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host322 = 612843748693805964906720 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host322).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host322 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged322_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host322 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host322).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host322 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged322_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host322 = -635816001415918466822400 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host322).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host322 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged322_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host322 = -27501326128684344993350400 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host322).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host322 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged322_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host322 = 17348100916783426242192000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host322).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host322 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged322_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host322 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host322).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host322 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged322_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host322 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host322).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host322 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged322_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host322 = 8845916082719789452896000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host322).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host322 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged322_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host322 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host322).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host322 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged322_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host322 = -7720927005913679094192000 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host322).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host322 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged322_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host322 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host322).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host322 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged322_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host322 = 1850811795086382262303200 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host322).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host322 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged322_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host322 = -1283194599874679509200000 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host322).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host322 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged322_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host322 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host322).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host322 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged322_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host322 = -155543454674113572395520 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host322).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host322 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged322_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host322 = 3645553371777685971053280 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host322).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host322 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged322_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host322 = 2136519777043539699412800 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host322).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host322 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged322_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host322 = -58240429363706043196320 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host322).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked323 : score (matrix 8 0x41009b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host323 = matrix 8 0x41009b3 :=
    padded_eq 0x41009b3 Erdos23Certificate103R1H8Core.padding323 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host323 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags323_4, Erdos23Certificate103R1H8Core.tagsOK323_4, Erdos23Certificate103R1H8Core.tagLabelsOK323_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host323 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags323_5, Erdos23Certificate103R1H8Core.tagsOK323_5, Erdos23Certificate103R1H8Core.tagLabelsOK323_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host323 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags323_6, Erdos23Certificate103R1H8Core.tagsOK323_6, Erdos23Certificate103R1H8Core.tagLabelsOK323_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host323 = 1485664418188800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host323).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host323 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged323_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host323 = -90209845248000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host323).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host323 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged323_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host323 = -97248652128000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host323).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host323 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged323_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host323 = -687747759466194035093280 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host323).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host323 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged323_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host323 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host323).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host323 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged323_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host323 = 2208498595893964412812800 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host323).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host323 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged323_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host323 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host323).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host323 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged323_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host323 = -2939765142115145829312000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host323).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host323 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged323_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host323 = -7902315187235993914588800 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host323).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host323 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged323_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host323 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host323).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host323 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged323_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host323 = 9140723105462218260979200 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host323).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host323 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged323_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host323 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host323).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host323 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged323_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host323 = -8984116344263867669664000 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host323).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host323 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged323_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host323 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host323).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host323 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged323_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host323 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host323).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host323 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged323_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host323 = -765803080913382904982400 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host323).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host323 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged323_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host323 = 798123867858721392998400 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host323).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host323 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged323_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host323 = 680526434249571569212800 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host323).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host323 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged323_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host323 = 6370273261365182998093440 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host323).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host323 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged323_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host323 = 725153796283038380728320 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host323).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host323 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged323_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host323 = -58242532069087338815520 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host323).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked324 : score (matrix 8 0x81009b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host324 = matrix 8 0x81009b3 :=
    padded_eq 0x81009b3 Erdos23Certificate103R1H8Core.padding324 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host324 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags324_4, Erdos23Certificate103R1H8Core.tagsOK324_4, Erdos23Certificate103R1H8Core.tagLabelsOK324_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host324 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags324_5, Erdos23Certificate103R1H8Core.tagsOK324_5, Erdos23Certificate103R1H8Core.tagLabelsOK324_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host324 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags324_6, Erdos23Certificate103R1H8Core.tagsOK324_6, Erdos23Certificate103R1H8Core.tagLabelsOK324_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host324 = -1353668641574400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host324).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host324 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged324_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host324 = 283830976512000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host324).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host324 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged324_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host324 = -504531855648000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host324).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host324 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged324_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host324 = -687747759466194035093280 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host324).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host324 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged324_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host324 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host324).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host324 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged324_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host324 = -1707282194251171153564800 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host324).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host324 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged324_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host324 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host324).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host324 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged324_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host324 = -5375932798988204871408000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host324).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host324 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged324_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host324 = -22904322790650843843604800 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host324).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host324 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged324_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host324 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host324).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host324 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged324_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host324 = 24206857806378469336185600 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host324).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host324 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged324_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host324 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host324).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host324 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged324_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host324 = -16157476838980164827376000 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host324).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host324 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged324_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host324 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host324).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host324 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged324_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host324 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host324).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host324 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged324_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host324 = -1316945738041331264553600 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host324).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host324 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged324_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host324 = -3828745916873952563174400 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host324).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host324 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged324_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host324 = -351618772850628961581120 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host324).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host324 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged324_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host324 = 951619717416671765141760 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host324).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host324 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged324_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host324 = -480092448487827346814400 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host324).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host324 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged324_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host324 = -29226057255505577765843040 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host324).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked325 : score (matrix 8 0x19b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host325 = matrix 8 0x19b3 :=
    padded_eq 0x19b3 Erdos23Certificate103R1H8Core.padding325 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host325 = 2724902468812800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host325).trans Erdos23Certificate103R1H8Core.value325_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host325 = -1025311899648000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host325).trans Erdos23Certificate103R1H8Core.value325_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host325 = 1288552152384000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host325).trans Erdos23Certificate103R1H8Core.value325_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host325 = 6848187102282188789445120 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host325).trans Erdos23Certificate103R1H8Core.value325_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host325 = -1424192132160000000000000 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host325).trans Erdos23Certificate103R1H8Core.value325_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host325 = -21552048084286121652979200 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host325).trans Erdos23Certificate103R1H8Core.value325_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host325 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host325).trans Erdos23Certificate103R1H8Core.value325_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host325 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host325).trans Erdos23Certificate103R1H8Core.value325_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host325 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host325).trans Erdos23Certificate103R1H8Core.value325_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host325 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host325).trans Erdos23Certificate103R1H8Core.value325_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host325 = -28058107925227944863923200 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host325).trans Erdos23Certificate103R1H8Core.value325_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host325 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host325).trans Erdos23Certificate103R1H8Core.value325_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host325 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host325).trans Erdos23Certificate103R1H8Core.value325_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host325 = 1865658974400000000000000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host325).trans Erdos23Certificate103R1H8Core.value325_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host325 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host325).trans Erdos23Certificate103R1H8Core.value325_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host325 = 22591128951781895261836800 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host325).trans Erdos23Certificate103R1H8Core.value325_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host325 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host325).trans Erdos23Certificate103R1H8Core.value325_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host325 = 0 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host325).trans Erdos23Certificate103R1H8Core.value325_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host325 = 8798391074539349093088000 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host325).trans Erdos23Certificate103R1H8Core.value325_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host325 = 7884652634947683453096960 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host325).trans Erdos23Certificate103R1H8Core.value325_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host325 = -58186682174149919435520 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host325).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked326 : score (matrix 8 0x80019b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host326 = matrix 8 0x80019b3 :=
    padded_eq 0x80019b3 Erdos23Certificate103R1H8Core.padding326 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host326 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags326_4, Erdos23Certificate103R1H8Core.tagsOK326_4, Erdos23Certificate103R1H8Core.tagLabelsOK326_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host326 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags326_5, Erdos23Certificate103R1H8Core.tagsOK326_5, Erdos23Certificate103R1H8Core.tagLabelsOK326_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host326 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags326_6, Erdos23Certificate103R1H8Core.tagsOK326_6, Erdos23Certificate103R1H8Core.tagLabelsOK326_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host326 = 3324993455001600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host326).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host326 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged326_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host326 = 567661953024000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host326).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host326 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged326_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host326 = -1788657362496000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host326).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host326 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged326_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host326 = 1645821069642188789445120 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host326).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host326 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged326_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host326 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host326).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host326 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged326_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host326 = -8645072967027808447219200 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host326).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host326 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged326_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host326 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host326).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host326 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged326_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host326 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host326).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host326 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged326_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host326 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host326).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host326 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged326_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host326 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host326).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host326 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged326_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host326 = -21985574910301142297395200 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host326).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host326 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged326_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host326 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host326).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host326 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged326_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host326 = 25229186798183818097817600 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host326).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host326 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged326_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host326 = 1252406429568000000000000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host326).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host326 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged326_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host326 = 735337384704000000000000 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host326).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host326 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged326_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host326 = -23122182251270981793945600 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host326).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host326 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged326_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host326 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host326).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host326 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged326_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host326 = 0 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host326).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host326 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged326_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host326 = -351309607886133684403200 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host326).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host326 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged326_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host326 = -655174497759555438981120 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host326).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host326 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged326_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host326 = -23792564506618014774681600 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host326).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked327 : score (matrix 8 0x99b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host327 = matrix 8 0x99b3 :=
    padded_eq 0x99b3 Erdos23Certificate103R1H8Core.padding327 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host327 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags327_4, Erdos23Certificate103R1H8Core.tagsOK327_4, Erdos23Certificate103R1H8Core.tagLabelsOK327_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host327 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags327_5, Erdos23Certificate103R1H8Core.tagsOK327_5, Erdos23Certificate103R1H8Core.tagLabelsOK327_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host327 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags327_6, Erdos23Certificate103R1H8Core.tagsOK327_6, Erdos23Certificate103R1H8Core.tagLabelsOK327_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host327 = 7128378611251200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host327).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host327 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged327_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host327 = -180419690496000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host327).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host327 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged327_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host327 = 1169791585344000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host327).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host327 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged327_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host327 = 5126162240533683716814720 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host327).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host327 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged327_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host327 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host327).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host327 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged327_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host327 = -2568179652833200156588800 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host327).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host327 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged327_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host327 = -25830623559256959782361600 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host327).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host327 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged327_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host327 = 8424297419459633909740800 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host327).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host327 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged327_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host327 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host327).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host327 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged327_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host327 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host327).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host327 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged327_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host327 = -3629511746765597902694400 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host327).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host327 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged327_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host327 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host327).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host327 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged327_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host327 = -15434575224696726830409600 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host327).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host327 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged327_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host327 = 1173082588416000000000000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host327).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host327 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged327_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host327 = 12093541146019140053342400 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host327).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host327 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged327_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host327 = 11509903973674300660473600 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host327).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host327 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged327_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host327 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host327).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host327 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged327_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host327 = -353088155559644402846400 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host327).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host327 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged327_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host327 = -1137161385268879101451200 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host327).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host327 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged327_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host327 = 2450066943303898777512960 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host327).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host327 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged327_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host327 = -58334906875151058467520 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host327).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked328 : score (matrix 8 0x2099b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host328 = matrix 8 0x2099b3 :=
    padded_eq 0x2099b3 Erdos23Certificate103R1H8Core.padding328 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host328 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags328_4, Erdos23Certificate103R1H8Core.tagsOK328_4, Erdos23Certificate103R1H8Core.tagLabelsOK328_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host328 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags328_5, Erdos23Certificate103R1H8Core.tagsOK328_5, Erdos23Certificate103R1H8Core.tagLabelsOK328_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host328 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags328_6, Erdos23Certificate103R1H8Core.tagsOK328_6, Erdos23Certificate103R1H8Core.tagLabelsOK328_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host328 = 6537795041203200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host328).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host328 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged328_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host328 = -508255469568000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host328).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host328 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged328_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host328 = 1576546527456000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host328).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host328 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged328_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host328 = 3407474622221944049623680 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host328).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host328 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged328_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host328 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host328).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host328 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged328_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host328 = 11814452754407101763136000 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host328).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host328 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged328_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host328 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host328).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host328 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged328_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host328 = -8361844870497310806336000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host328).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host328 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged328_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host328 = -2252896113183344372678400 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host328).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host328 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged328_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host328 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host328).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host328 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged328_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host328 = 4746874382047323489830400 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host328).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host328 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged328_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host328 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host328).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host328 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged328_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host328 = -26770906776635943466867200 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host328).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host328 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged328_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host328 = 1665818442720000000000000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host328).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host328 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged328_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host328 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host328).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host328 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged328_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host328 = 11687278510004428461110400 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host328).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host328 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged328_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host328 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host328).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host328 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged328_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host328 = 193316041709315023927680 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host328).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host328 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged328_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host328 = -2658724151810767819056000 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host328).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host328 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged328_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host328 = -1135187252903868229320960 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host328).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host328 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged328_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host328 = -58258312829921906630400 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host328).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked329 : score (matrix 8 0x4099b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host329 = matrix 8 0x4099b3 :=
    padded_eq 0x4099b3 Erdos23Certificate103R1H8Core.padding329 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host329 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags329_4, Erdos23Certificate103R1H8Core.tagsOK329_4, Erdos23Certificate103R1H8Core.tagLabelsOK329_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host329 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags329_5, Erdos23Certificate103R1H8Core.tagsOK329_5, Erdos23Certificate103R1H8Core.tagLabelsOK329_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host329 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags329_6, Erdos23Certificate103R1H8Core.tagsOK329_6, Erdos23Certificate103R1H8Core.tagLabelsOK329_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host329 = 6773433190041600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host329).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host329 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged329_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host329 = -268429295616000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host329).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host329 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged329_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host329 = 124698595392000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host329).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host329 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged329_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host329 = 4514661723405915044479680 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host329).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host329 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged329_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host329 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host329).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host329 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged329_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host329 = -546689534885439562598400 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host329).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host329 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged329_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host329 = -9900169092628132278816000 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host329).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host329 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged329_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host329 = -7018583918276332009843200 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host329).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host329 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged329_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host329 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host329).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host329 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged329_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host329 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host329).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host329 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged329_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host329 = -505084868374720801536000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host329).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host329 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged329_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host329 = 13484489506266552404601600 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host329).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host329 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged329_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host329 = -6796024743572125875417600 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host329).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host329 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged329_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host329 = 522073222887325239417600 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host329).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host329 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged329_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host329 = 1142606507834005793632800 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host329).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host329 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged329_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host329 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host329).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host329 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged329_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host329 = -707772307276800000000000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host329).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host329 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged329_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host329 = 759519721714684980960000 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host329).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host329 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged329_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host329 = 463755792296746674086400 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host329).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host329 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged329_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host329 = -2100865402334373638690880 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host329).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host329 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged329_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host329 = -58380903125094029724000 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host329).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checkedWindow315 (i : Fin 15) :
    score (matrix 8 (FlagHosts8.masks8[315 + i.val]?.getD 0)) < 0 := by
  fin_cases i
  · exact checked315
  · exact checked316
  · exact checked317
  · exact checked318
  · exact checked319
  · exact checked320
  · exact checked321
  · exact checked322
  · exact checked323
  · exact checked324
  · exact checked325
  · exact checked326
  · exact checked327
  · exact checked328
  · exact checked329
end Erdos23Certificate103R1H8
