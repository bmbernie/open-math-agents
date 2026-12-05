import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8CoreHost210
import Erdos23Certificate103R1H8CoreHost211
import Erdos23Certificate103R1H8CoreHost212
import Erdos23Certificate103R1H8CoreHost213
import Erdos23Certificate103R1H8CoreTaggedHost214
import Erdos23Certificate103R1H8CoreHost215
import Erdos23Certificate103R1H8CoreTaggedHost216
import Erdos23Certificate103R1H8CoreTaggedHost217
import Erdos23Certificate103R1H8CoreTaggedHost218
import Erdos23Certificate103R1H8CoreTaggedHost219
import Erdos23Certificate103R1H8CoreTaggedHost220
import Erdos23Certificate103R1H8CoreTaggedHost221
import Erdos23Certificate103R1H8CoreTaggedHost222
import Erdos23Certificate103R1H8CoreHost223
import Erdos23Certificate103R1H8CoreHost224

namespace Erdos23Certificate103R1H8
open Erdos23Enumeration
set_option maxHeartbeats 400000
set_option maxRecDepth 12000

theorem checked210 : score (matrix 8 0x73) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host210 = matrix 8 0x73 :=
    padded_eq 0x73 Erdos23Certificate103R1H8Core.padding210 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host210 = -21711158771328000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host210).trans Erdos23Certificate103R1H8Core.value210_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host210 = 1060515741696000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host210).trans Erdos23Certificate103R1H8Core.value210_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host210 = 0 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host210).trans Erdos23Certificate103R1H8Core.value210_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host210 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host210).trans Erdos23Certificate103R1H8Core.value210_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host210 = -1048485084576000000000000 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host210).trans Erdos23Certificate103R1H8Core.value210_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host210 = -1394373497182968940329600 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host210).trans Erdos23Certificate103R1H8Core.value210_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host210 = 2706749345420635358073600 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host210).trans Erdos23Certificate103R1H8Core.value210_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host210 = 8245552533686886430137600 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host210).trans Erdos23Certificate103R1H8Core.value210_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host210 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host210).trans Erdos23Certificate103R1H8Core.value210_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host210 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host210).trans Erdos23Certificate103R1H8Core.value210_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host210 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host210).trans Erdos23Certificate103R1H8Core.value210_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host210 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host210).trans Erdos23Certificate103R1H8Core.value210_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host210 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host210).trans Erdos23Certificate103R1H8Core.value210_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host210 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host210).trans Erdos23Certificate103R1H8Core.value210_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host210 = 3505542034412685043584000 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host210).trans Erdos23Certificate103R1H8Core.value210_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host210 = -1769081049152029545523200 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host210).trans Erdos23Certificate103R1H8Core.value210_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host210 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host210).trans Erdos23Certificate103R1H8Core.value210_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host210 = 28598141617346760560640 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host210).trans Erdos23Certificate103R1H8Core.value210_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host210 = 6289323469245998095636800 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host210).trans Erdos23Certificate103R1H8Core.value210_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host210 = 4028606253496529983209600 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host210).trans Erdos23Certificate103R1H8Core.value210_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host210 = -58210882662916814650560 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host210).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked211 : score (matrix 8 0x473) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host211 = matrix 8 0x473 :=
    padded_eq 0x473 Erdos23Certificate103R1H8Core.padding211 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host211 = -12644367831014400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host211).trans Erdos23Certificate103R1H8Core.value211_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host211 = -81408884736000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host211).trans Erdos23Certificate103R1H8Core.value211_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host211 = 763036643232000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host211).trans Erdos23Certificate103R1H8Core.value211_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host211 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host211).trans Erdos23Certificate103R1H8Core.value211_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host211 = -1056281956800000000000000 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host211).trans Erdos23Certificate103R1H8Core.value211_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host211 = 11850746171861645801049600 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host211).trans Erdos23Certificate103R1H8Core.value211_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host211 = -2298087254939842463155200 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host211).trans Erdos23Certificate103R1H8Core.value211_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host211 = 251976729254047122124800 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host211).trans Erdos23Certificate103R1H8Core.value211_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host211 = 1272335352167122899609600 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host211).trans Erdos23Certificate103R1H8Core.value211_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host211 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host211).trans Erdos23Certificate103R1H8Core.value211_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host211 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host211).trans Erdos23Certificate103R1H8Core.value211_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host211 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host211).trans Erdos23Certificate103R1H8Core.value211_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host211 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host211).trans Erdos23Certificate103R1H8Core.value211_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host211 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host211).trans Erdos23Certificate103R1H8Core.value211_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host211 = -4769636854795884699744000 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host211).trans Erdos23Certificate103R1H8Core.value211_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host211 = 2288766827491267961548800 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host211).trans Erdos23Certificate103R1H8Core.value211_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host211 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host211).trans Erdos23Certificate103R1H8Core.value211_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host211 = 100009365420176643308160 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host211).trans Erdos23Certificate103R1H8Core.value211_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host211 = 1007825461324384867512000 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host211).trans Erdos23Certificate103R1H8Core.value211_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host211 = 3256901166923258632896000 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host211).trans Erdos23Certificate103R1H8Core.value211_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host211 = -58185064612223234850240 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host211).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked212 : score (matrix 8 0x8473) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host212 = matrix 8 0x8473 :=
    padded_eq 0x8473 Erdos23Certificate103R1H8Core.padding212 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host212 = -2108744018380800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host212).trans Erdos23Certificate103R1H8Core.value212_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host212 = -763483324416000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host212).trans Erdos23Certificate103R1H8Core.value212_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host212 = 2508816978720000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host212).trans Erdos23Certificate103R1H8Core.value212_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host212 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host212).trans Erdos23Certificate103R1H8Core.value212_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host212 = -1064078829024000000000000 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host212).trans Erdos23Certificate103R1H8Core.value212_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host212 = 5113140735387857268556800 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host212).trans Erdos23Certificate103R1H8Core.value212_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host212 = -2549819110431943232640000 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host212).trans Erdos23Certificate103R1H8Core.value212_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host212 = 879957894658746786796800 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host212).trans Erdos23Certificate103R1H8Core.value212_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host212 = 2177299021819006257465600 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host212).trans Erdos23Certificate103R1H8Core.value212_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host212 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host212).trans Erdos23Certificate103R1H8Core.value212_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host212 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host212).trans Erdos23Certificate103R1H8Core.value212_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host212 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host212).trans Erdos23Certificate103R1H8Core.value212_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host212 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host212).trans Erdos23Certificate103R1H8Core.value212_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host212 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host212).trans Erdos23Certificate103R1H8Core.value212_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host212 = -3107591769650073087211200 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host212).trans Erdos23Certificate103R1H8Core.value212_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host212 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host212).trans Erdos23Certificate103R1H8Core.value212_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host212 = -1006476862694400000000000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host212).trans Erdos23Certificate103R1H8Core.value212_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host212 = -238474324151818162314240 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host212).trans Erdos23Certificate103R1H8Core.value212_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host212 = -935231640721355727273600 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host212).trans Erdos23Certificate103R1H8Core.value212_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host212 = 1036489330737800619190080 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host212).trans Erdos23Certificate103R1H8Core.value212_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host212 = -58195918146979277429760 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host212).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked213 : score (matrix 8 0x208473) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host213 = matrix 8 0x208473 :=
    padded_eq 0x208473 Erdos23Certificate103R1H8Core.padding213 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host213 = 9030681107251200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host213).trans Erdos23Certificate103R1H8Core.value213_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host213 = -1445557764096000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host213).trans Erdos23Certificate103R1H8Core.value213_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host213 = 4616817043680000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host213).trans Erdos23Certificate103R1H8Core.value213_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host213 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host213).trans Erdos23Certificate103R1H8Core.value213_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host213 = -1071875701248000000000000 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host213).trans Erdos23Certificate103R1H8Core.value213_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host213 = -9514182914872642392595200 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host213).trans Erdos23Certificate103R1H8Core.value213_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host213 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host213).trans Erdos23Certificate103R1H8Core.value213_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host213 = -7623498027004966597248000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host213).trans Erdos23Certificate103R1H8Core.value213_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host213 = 4792705145564747188608000 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host213).trans Erdos23Certificate103R1H8Core.value213_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host213 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host213).trans Erdos23Certificate103R1H8Core.value213_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host213 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host213).trans Erdos23Certificate103R1H8Core.value213_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host213 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host213).trans Erdos23Certificate103R1H8Core.value213_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host213 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host213).trans Erdos23Certificate103R1H8Core.value213_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host213 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host213).trans Erdos23Certificate103R1H8Core.value213_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host213 = -4714136463305183705568000 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host213).trans Erdos23Certificate103R1H8Core.value213_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host213 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host213).trans Erdos23Certificate103R1H8Core.value213_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host213 = 3849146796211200000000000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host213).trans Erdos23Certificate103R1H8Core.value213_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host213 = 3302944672043435758137600 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host213).trans Erdos23Certificate103R1H8Core.value213_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host213 = -2496624285948124877769600 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host213).trans Erdos23Certificate103R1H8Core.value213_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host213 = 1215293243718663090078720 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host213).trans Erdos23Certificate103R1H8Core.value213_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host213 = -58287148005671536356480 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host213).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked214 : score (matrix 8 0x408473) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host214 = matrix 8 0x408473 :=
    padded_eq 0x408473 Erdos23Certificate103R1H8Core.padding214 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host214 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags214_4, Erdos23Certificate103R1H8Core.tagsOK214_4, Erdos23Certificate103R1H8Core.tagLabelsOK214_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host214 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags214_5, Erdos23Certificate103R1H8Core.tagsOK214_5, Erdos23Certificate103R1H8Core.tagLabelsOK214_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host214 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags214_6, Erdos23Certificate103R1H8Core.tagsOK214_6, Erdos23Certificate103R1H8Core.tagLabelsOK214_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host214 = 1463290421414400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host214).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host214 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged214_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host214 = -512655949824000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host214).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host214 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged214_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host214 = 1707183151200000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host214).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host214 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged214_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host214 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host214).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host214 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged214_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host214 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host214).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host214 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged214_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host214 = 132219311387625361497600 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host214).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host214 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged214_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host214 = -8284645047539975956444800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host214).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host214 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged214_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host214 = 2283803625121588556784000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host214).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host214 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged214_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host214 = -7076624757800318785440000 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host214).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host214 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged214_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host214 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host214).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host214 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged214_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host214 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host214).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host214 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged214_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host214 = 16122542508190135926374400 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host214).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host214 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged214_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host214 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host214).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host214 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged214_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host214 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host214).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host214 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged214_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host214 = -2984101392724004739232800 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host214).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host214 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged214_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host214 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host214).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host214 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged214_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host214 = -774261631526400000000000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host214).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host214 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged214_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host214 = 65538884215501198332480 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host214).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host214 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged214_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host214 = -311081611384934149132800 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host214).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host214 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged214_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host214 = -1889465273878011323254080 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host214).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host214 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged214_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host214 = -58257763148393910516000 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host214).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked215 : score (matrix 8 0x1008473) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host215 = matrix 8 0x1008473 :=
    padded_eq 0x1008473 Erdos23Certificate103R1H8Core.padding215 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host215 = 238015605888000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host215).trans Erdos23Certificate103R1H8Core.value215_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host215 = -1025311899648000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host215).trans Erdos23Certificate103R1H8Core.value215_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host215 = 662745575520000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host215).trans Erdos23Certificate103R1H8Core.value215_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host215 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host215).trans Erdos23Certificate103R1H8Core.value215_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host215 = -1424192132160000000000000 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host215).trans Erdos23Certificate103R1H8Core.value215_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host215 = -8227723472211045972441600 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host215).trans Erdos23Certificate103R1H8Core.value215_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host215 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host215).trans Erdos23Certificate103R1H8Core.value215_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host215 = -824401011979848845088000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host215).trans Erdos23Certificate103R1H8Core.value215_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host215 = 1779443350482713958950400 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host215).trans Erdos23Certificate103R1H8Core.value215_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host215 = 2906551162509182751225600 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host215).trans Erdos23Certificate103R1H8Core.value215_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host215 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host215).trans Erdos23Certificate103R1H8Core.value215_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host215 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host215).trans Erdos23Certificate103R1H8Core.value215_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host215 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host215).trans Erdos23Certificate103R1H8Core.value215_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host215 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host215).trans Erdos23Certificate103R1H8Core.value215_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host215 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host215).trans Erdos23Certificate103R1H8Core.value215_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host215 = 2299351873296562071724800 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host215).trans Erdos23Certificate103R1H8Core.value215_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host215 = 1859589714409221615206400 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host215).trans Erdos23Certificate103R1H8Core.value215_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host215 = -57645555458084102705280 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host215).trans Erdos23Certificate103R1H8Core.value215_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host215 = -157439155792734072570240 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host215).trans Erdos23Certificate103R1H8Core.value215_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host215 = 1912750170769664518885440 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host215).trans Erdos23Certificate103R1H8Core.value215_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host215 = -58265774374368076812480 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host215).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked216 : score (matrix 8 0x2008473) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host216 = matrix 8 0x2008473 :=
    padded_eq 0x2008473 Erdos23Certificate103R1H8Core.padding216 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host216 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags216_4, Erdos23Certificate103R1H8Core.tagsOK216_4, Erdos23Certificate103R1H8Core.tagLabelsOK216_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host216 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags216_5, Erdos23Certificate103R1H8Core.tagsOK216_5, Erdos23Certificate103R1H8Core.tagLabelsOK216_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host216 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags216_6, Erdos23Certificate103R1H8Core.tagsOK216_6, Erdos23Certificate103R1H8Core.tagLabelsOK216_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host216 = 3461331850214400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host216).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host216 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged216_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host216 = 281630736384000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host216).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host216 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged216_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host216 = 1951143924576000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host216).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host216 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged216_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host216 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host216).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host216 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged216_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host216 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host216).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host216 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged216_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host216 = -324479970420252659568000 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host216).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host216 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged216_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host216 = -4968418895731029020198400 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host216).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host216 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged216_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host216 = -5856577457005386112838400 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host216).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host216 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged216_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host216 = 882801637309229034988800 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host216).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host216 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged216_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host216 = 12210821131069814364172800 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host216).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host216 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged216_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host216 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host216).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host216 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged216_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host216 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host216).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host216 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged216_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host216 = -615011770501500447993600 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host216).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host216 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged216_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host216 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host216).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host216 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged216_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host216 = -787397196512030013600000 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host216).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host216 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged216_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host216 = -3836584621882050837206400 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host216).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host216 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged216_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host216 = -774261631526400000000000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host216).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host216 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged216_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host216 = -212087932083429667587840 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host216).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host216 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged216_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host216 = -986508927315351323527680 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host216).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host216 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged216_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host216 = -484609317361094044781760 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host216).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host216 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged216_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host216 = -58208440785080728140480 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host216).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked217 : score (matrix 8 0x10473) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host217 = matrix 8 0x10473 :=
    padded_eq 0x10473 Erdos23Certificate103R1H8Core.padding217 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host217 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags217_4, Erdos23Certificate103R1H8Core.tagsOK217_4, Erdos23Certificate103R1H8Core.tagLabelsOK217_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host217 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags217_5, Erdos23Certificate103R1H8Core.tagsOK217_5, Erdos23Certificate103R1H8Core.tagLabelsOK217_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host217 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags217_6, Erdos23Certificate103R1H8Core.tagsOK217_6, Erdos23Certificate103R1H8Core.tagLabelsOK217_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host217 = -7059463172928000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host217).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host217 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged217_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host217 = -380641542144000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host217).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host217 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged217_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host217 = 703656359712000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host217).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host217 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged217_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host217 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host217).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host217 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged217_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host217 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host217).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host217 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged217_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host217 = 1317740727877999382284800 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host217).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host217 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged217_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host217 = 4089848369952860972496000 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host217).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host217 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged217_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host217 = 176576545729728348048000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host217).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host217 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged217_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host217 = -3584109461613465549542400 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host217).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host217 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged217_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host217 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host217).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host217 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged217_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host217 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host217).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host217 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged217_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host217 = 3343666574607751216051200 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host217).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host217 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged217_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host217 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host217).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host217 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged217_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host217 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host217).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host217 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged217_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host217 = 1420251384197137718776800 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host217).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host217 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged217_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host217 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host217).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host217 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged217_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host217 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host217).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host217 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged217_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host217 = -1002486465932022042739200 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host217).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host217 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged217_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host217 = -1102674103699228997428800 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host217).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host217 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged217_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host217 = 2019383494105673368056000 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host217).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host217 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged217_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host217 = -58251290133565583997600 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host217).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked218 : score (matrix 8 0x410473) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host218 = matrix 8 0x410473 :=
    padded_eq 0x410473 Erdos23Certificate103R1H8Core.padding218 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host218 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags218_4, Erdos23Certificate103R1H8Core.tagsOK218_4, Erdos23Certificate103R1H8Core.tagLabelsOK218_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host218 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags218_5, Erdos23Certificate103R1H8Core.tagsOK218_5, Erdos23Certificate103R1H8Core.tagLabelsOK218_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host218 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags218_6, Erdos23Certificate103R1H8Core.tagsOK218_6, Erdos23Certificate103R1H8Core.tagLabelsOK218_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host218 = -2439322501017600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host218).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host218 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged218_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host218 = -840491728896000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host218).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host218 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged218_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host218 = 1288552152384000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host218).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host218 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged218_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host218 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host218).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host218 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged218_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host218 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host218).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host218 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged218_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host218 = -10365113169363523445203200 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host218).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host218 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged218_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host218 = 12158567255539362048537600 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host218).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host218 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged218_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host218 = -2402791216733203834176000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host218).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host218 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged218_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host218 = -1383938612453617374931200 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host218).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host218 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged218_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host218 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host218).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host218 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged218_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host218 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host218).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host218 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged218_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host218 = 6464819322691969773772800 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host218).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host218 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged218_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host218 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host218).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host218 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged218_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host218 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host218).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host218 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged218_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host218 = 23358168427408906444800 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host218).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host218 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged218_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host218 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host218).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host218 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged218_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host218 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host218).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host218 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged218_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host218 = -1034749175029376596968960 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host218).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host218 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged218_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host218 = 1170338573630229300374400 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host218).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host218 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged218_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host218 = -2697470253879040057977600 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host218).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host218 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged218_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host218 = -58241184699391280127360 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host218).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked219 : score (matrix 8 0x810473) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host219 = matrix 8 0x810473 :=
    padded_eq 0x810473 Erdos23Certificate103R1H8Core.padding219 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host219 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags219_4, Erdos23Certificate103R1H8Core.tagsOK219_4, Erdos23Certificate103R1H8Core.tagLabelsOK219_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host219 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags219_5, Erdos23Certificate103R1H8Core.tagsOK219_5, Erdos23Certificate103R1H8Core.tagLabelsOK219_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host219 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags219_6, Erdos23Certificate103R1H8Core.tagsOK219_6, Erdos23Certificate103R1H8Core.tagLabelsOK219_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host219 = -2582536175308800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host219).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host219 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged219_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host219 = -420245864448000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host219).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host219 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged219_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host219 = 624761906400000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host219).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host219 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged219_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host219 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host219).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host219 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged219_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host219 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host219).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host219 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged219_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host219 = 2967943436556196248576000 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host219).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host219 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged219_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host219 = 1451735481380509338163200 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host219).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host219 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged219_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host219 = 562703091811392384921600 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host219).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host219 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged219_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host219 = 22537541658615046069132800 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host219).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host219 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged219_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host219 = -1340581544337776348678400 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host219).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host219 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged219_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host219 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host219).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host219 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged219_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host219 = -9495205549320557829772800 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host219).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host219 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged219_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host219 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host219).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host219 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged219_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host219 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host219).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host219 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged219_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host219 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host219).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host219 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged219_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host219 = -10974306918752101477627200 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host219).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host219 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged219_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host219 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host219).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host219 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged219_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host219 = -1205360743267422504299520 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host219).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host219 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged219_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host219 = -476063583887567888596800 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host219).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host219 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged219_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host219 = -1708623059474408684540160 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host219).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host219 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged219_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host219 = -58237864033490692721280 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host219).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked220 : score (matrix 8 0x1010473) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host220 = matrix 8 0x1010473 :=
    padded_eq 0x1010473 Erdos23Certificate103R1H8Core.padding220 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host220 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags220_4, Erdos23Certificate103R1H8Core.tagsOK220_4, Erdos23Certificate103R1H8Core.tagLabelsOK220_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host220 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags220_5, Erdos23Certificate103R1H8Core.tagsOK220_5, Erdos23Certificate103R1H8Core.tagLabelsOK220_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host220 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags220_6, Erdos23Certificate103R1H8Core.tagsOK220_6, Erdos23Certificate103R1H8Core.tagLabelsOK220_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host220 = -2990961113817600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host220).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host220 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged220_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host220 = -92410085376000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host220).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host220 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged220_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host220 = -86431197600000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host220).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host220 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged220_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host220 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host220).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host220 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged220_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host220 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host220).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host220 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged220_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host220 = 663658005402552197155200 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host220).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host220 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged220_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host220 = -2850269092674961921084800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host220).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host220 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged220_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host220 = 2854526738580531621302400 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host220).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host220 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged220_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host220 = -2373927632960173077427200 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host220).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host220 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged220_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host220 = 4812423451346667719980800 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host220).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host220 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged220_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host220 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host220).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host220 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged220_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host220 = -952731184898868045696000 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host220).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host220 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged220_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host220 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host220).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host220 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged220_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host220 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host220).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host220 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged220_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host220 = -396486331357856294450400 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host220).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host220 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged220_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host220 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host220).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host220 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged220_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host220 = 2868457148759303224531200 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host220).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host220 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged220_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host220 = -847919545970923604020800 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host220).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host220 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged220_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host220 = -198450192974333688740160 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host220).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host220 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged220_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host220 = -467712064995137734637760 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host220).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host220 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged220_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host220 = -58233098536799603087520 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host220).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked221 : score (matrix 8 0x2010473) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host221 = matrix 8 0x2010473 :=
    padded_eq 0x2010473 Erdos23Certificate103R1H8Core.padding221 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host221 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags221_4, Erdos23Certificate103R1H8Core.tagsOK221_4, Erdos23Certificate103R1H8Core.tagLabelsOK221_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host221 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags221_5, Erdos23Certificate103R1H8Core.tagsOK221_5, Erdos23Certificate103R1H8Core.tagLabelsOK221_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host221 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags221_6, Erdos23Certificate103R1H8Core.tagsOK221_6, Erdos23Certificate103R1H8Core.tagLabelsOK221_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host221 = -1619606766873600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host221).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host221 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged221_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host221 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host221).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host221 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged221_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host221 = 799611719232000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host221).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host221 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged221_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host221 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host221).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host221 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged221_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host221 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host221).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host221 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged221_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host221 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host221).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host221 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged221_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host221 = -11059084308297626823139200 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host221).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host221 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged221_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host221 = 2392104160420814142777600 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host221).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host221 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged221_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host221 = -2016169557498764065094400 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host221).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host221 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged221_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host221 = 14694181777949446093896000 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host221).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host221 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged221_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host221 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host221).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host221 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged221_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host221 = 9549952369091630289561600 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host221).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host221 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged221_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host221 = -1666834619363686534953600 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host221).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host221 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged221_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host221 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host221).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host221 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged221_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host221 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host221).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host221 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged221_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host221 = -9456410255645450470089600 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host221).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host221 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged221_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host221 = -41242433360594289177600 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host221).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host221 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged221_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host221 = -880968380562190535084160 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host221).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host221 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged221_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host221 = 346538716803396133423200 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host221).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host221 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged221_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host221 = -1100313222861998661235200 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host221).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host221 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged221_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host221 = -58240800966624719115360 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host221).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked222 : score (matrix 8 0x8010473) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host222 = matrix 8 0x8010473 :=
    padded_eq 0x8010473 Erdos23Certificate103R1H8Core.padding222 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host222 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags222_4, Erdos23Certificate103R1H8Core.tagsOK222_4, Erdos23Certificate103R1H8Core.tagLabelsOK222_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host222 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags222_5, Erdos23Certificate103R1H8Core.tagsOK222_5, Erdos23Certificate103R1H8Core.tagLabelsOK222_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host222 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags222_6, Erdos23Certificate103R1H8Core.tagsOK222_6, Erdos23Certificate103R1H8Core.tagLabelsOK222_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host222 = -3063143725747200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host222).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host222 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged222_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host222 = 327835779072000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host222).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host222 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged222_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host222 = 295413739488000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host222).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host222 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged222_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host222 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host222).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host222 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged222_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host222 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host222).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host222 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged222_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host222 = -773146786702250915539200 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host222).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host222 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged222_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host222 = 9945468852484971135974400 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host222).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host222 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged222_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host222 = -201014638917613379712000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host222).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host222 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged222_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host222 = -4875969336209885489068800 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host222).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host222 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged222_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host222 = -4569824642044534642857600 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host222).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host222 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged222_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host222 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host222).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host222 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged222_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host222 = 777805700929647774796800 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host222).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host222 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged222_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host222 = 6227262815265985683456000 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host222).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host222 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged222_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host222 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host222).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host222 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged222_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host222 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host222).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host222 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged222_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host222 = -5359810535580907592971200 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host222).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host222 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged222_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host222 = 1878483489871543187212800 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host222).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host222 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged222_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host222 = -545696990282028195401280 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host222).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host222 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged222_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host222 = 701730728484672178026720 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host222).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host222 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged222_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host222 = -823632876791300607439680 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host222).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host222 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged222_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host222 = -58238426678900863523040 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host222).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked223 : score (matrix 8 0x40473) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host223 = matrix 8 0x40473 :=
    padded_eq 0x40473 Erdos23Certificate103R1H8Core.padding223 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host223 = -8448362161459200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host223).trans Erdos23Certificate103R1H8Core.value223_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host223 = -387242262528000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host223).trans Erdos23Certificate103R1H8Core.value223_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host223 = 251516439840000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host223).trans Erdos23Certificate103R1H8Core.value223_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host223 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host223).trans Erdos23Certificate103R1H8Core.value223_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host223 = -1416395259936000000000000 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host223).trans Erdos23Certificate103R1H8Core.value223_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host223 = -3715709631160266229996800 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host223).trans Erdos23Certificate103R1H8Core.value223_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host223 = 5635576484508407481446400 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host223).trans Erdos23Certificate103R1H8Core.value223_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host223 = 1261743534019799442028800 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host223).trans Erdos23Certificate103R1H8Core.value223_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host223 = 545918155993911067718400 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host223).trans Erdos23Certificate103R1H8Core.value223_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host223 = 265766681050055837740800 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host223).trans Erdos23Certificate103R1H8Core.value223_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host223 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host223).trans Erdos23Certificate103R1H8Core.value223_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host223 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host223).trans Erdos23Certificate103R1H8Core.value223_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host223 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host223).trans Erdos23Certificate103R1H8Core.value223_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host223 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host223).trans Erdos23Certificate103R1H8Core.value223_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host223 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host223).trans Erdos23Certificate103R1H8Core.value223_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host223 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host223).trans Erdos23Certificate103R1H8Core.value223_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host223 = 827177403839595217344000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host223).trans Erdos23Certificate103R1H8Core.value223_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host223 = 705224253270287407714560 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host223).trans Erdos23Certificate103R1H8Core.value223_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host223 = 1794683714982236203515840 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host223).trans Erdos23Certificate103R1H8Core.value223_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host223 = 2621945436053949472005120 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host223).trans Erdos23Certificate103R1H8Core.value223_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host223 = -58157211525224100482880 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host223).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked224 : score (matrix 8 0x1040473) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host224 = matrix 8 0x1040473 :=
    padded_eq 0x1040473 Erdos23Certificate103R1H8Core.padding224 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host224 = -4073022255052800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host224).trans Erdos23Certificate103R1H8Core.value224_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host224 = -1025311899648000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host224).trans Erdos23Certificate103R1H8Core.value224_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host224 = 568945264704000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host224).trans Erdos23Certificate103R1H8Core.value224_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host224 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host224).trans Erdos23Certificate103R1H8Core.value224_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host224 = -1424192132160000000000000 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host224).trans Erdos23Certificate103R1H8Core.value224_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host224 = -9626538919980017770214400 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host224).trans Erdos23Certificate103R1H8Core.value224_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host224 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host224).trans Erdos23Certificate103R1H8Core.value224_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host224 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host224).trans Erdos23Certificate103R1H8Core.value224_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host224 = 10283995109488743796377600 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host224).trans Erdos23Certificate103R1H8Core.value224_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host224 = -2724517884395796966374400 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host224).trans Erdos23Certificate103R1H8Core.value224_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host224 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host224).trans Erdos23Certificate103R1H8Core.value224_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host224 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host224).trans Erdos23Certificate103R1H8Core.value224_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host224 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host224).trans Erdos23Certificate103R1H8Core.value224_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host224 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host224).trans Erdos23Certificate103R1H8Core.value224_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host224 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host224).trans Erdos23Certificate103R1H8Core.value224_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host224 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host224).trans Erdos23Certificate103R1H8Core.value224_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host224 = 5112578984214030228633600 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host224).trans Erdos23Certificate103R1H8Core.value224_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host224 = -274919153854724914187520 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host224).trans Erdos23Certificate103R1H8Core.value224_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host224 = 378185768054986722151680 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host224).trans Erdos23Certificate103R1H8Core.value224_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host224 = 2746617674951138814950400 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host224).trans Erdos23Certificate103R1H8Core.value224_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host224 = -58179443678440088663040 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host224).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checkedWindow210 (i : Fin 15) :
    score (matrix 8 (FlagHosts8.masks8[210 + i.val]?.getD 0)) < 0 := by
  fin_cases i
  · exact checked210
  · exact checked211
  · exact checked212
  · exact checked213
  · exact checked214
  · exact checked215
  · exact checked216
  · exact checked217
  · exact checked218
  · exact checked219
  · exact checked220
  · exact checked221
  · exact checked222
  · exact checked223
  · exact checked224
end Erdos23Certificate103R1H8
