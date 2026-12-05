import Erdos23Certificate103R1H8CoreBridge
import Erdos23Certificate103R1H8CoreHost60
import Erdos23Certificate103R1H8CoreHost61
import Erdos23Certificate103R1H8CoreHost62
import Erdos23Certificate103R1H8CoreHost63
import Erdos23Certificate103R1H8CoreHost64
import Erdos23Certificate103R1H8CoreHost65
import Erdos23Certificate103R1H8CoreHost66
import Erdos23Certificate103R1H8CoreHost67
import Erdos23Certificate103R1H8CoreHost68
import Erdos23Certificate103R1H8CoreHost69
import Erdos23Certificate103R1H8CoreHost70
import Erdos23Certificate103R1H8CoreHost71
import Erdos23Certificate103R1H8CoreHost72
import Erdos23Certificate103R1H8CoreHost73
import Erdos23Certificate103R1H8CoreHost74

namespace Erdos23Certificate103R1H8
open Erdos23Enumeration
set_option maxHeartbeats 400000
set_option maxRecDepth 12000

theorem checked60 : score (matrix 8 0x4108b) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host60 = matrix 8 0x4108b :=
    padded_eq 0x4108b Erdos23Certificate103R1H8Core.padding60 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host60 = -20106175769049600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host60).trans Erdos23Certificate103R1H8Core.value60_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host60 = 415845384192000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host60).trans Erdos23Certificate103R1H8Core.value60_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host60 = -358009961184000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host60).trans Erdos23Certificate103R1H8Core.value60_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host60 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host60).trans Erdos23Certificate103R1H8Core.value60_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host60 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host60).trans Erdos23Certificate103R1H8Core.value60_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host60 = -1855969769316546210816000 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host60).trans Erdos23Certificate103R1H8Core.value60_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host60 = -38186478165332012675155200 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host60).trans Erdos23Certificate103R1H8Core.value60_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host60 = 7613253187182093079584000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host60).trans Erdos23Certificate103R1H8Core.value60_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host60 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host60).trans Erdos23Certificate103R1H8Core.value60_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host60 = -5540715502317755831865600 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host60).trans Erdos23Certificate103R1H8Core.value60_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host60 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host60).trans Erdos23Certificate103R1H8Core.value60_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host60 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host60).trans Erdos23Certificate103R1H8Core.value60_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host60 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host60).trans Erdos23Certificate103R1H8Core.value60_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host60 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host60).trans Erdos23Certificate103R1H8Core.value60_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host60 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host60).trans Erdos23Certificate103R1H8Core.value60_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host60 = 59596192587299719503096000 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host60).trans Erdos23Certificate103R1H8Core.value60_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host60 = -5876821529404234270099200 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host60).trans Erdos23Certificate103R1H8Core.value60_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host60 = 1007754926710426996193280 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host60).trans Erdos23Certificate103R1H8Core.value60_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host60 = 727385891401431166708800 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host60).trans Erdos23Certificate103R1H8Core.value60_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host60 = 2505464301136338780468480 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host60).trans Erdos23Certificate103R1H8Core.value60_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host60 = -58274418682139461885440 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host60).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked61 : score (matrix 8 0x204108b) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host61 = matrix 8 0x204108b :=
    padded_eq 0x204108b Erdos23Certificate103R1H8Core.padding61 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host61 = -15812852807692800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host61).trans Erdos23Certificate103R1H8Core.value61_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host61 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host61).trans Erdos23Certificate103R1H8Core.value61_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host61 = -319644175008000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host61).trans Erdos23Certificate103R1H8Core.value61_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host61 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host61).trans Erdos23Certificate103R1H8Core.value61_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host61 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host61).trans Erdos23Certificate103R1H8Core.value61_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host61 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host61).trans Erdos23Certificate103R1H8Core.value61_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host61 = -12712789769300279986694400 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host61).trans Erdos23Certificate103R1H8Core.value61_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host61 = 2009925523168891440019200 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host61).trans Erdos23Certificate103R1H8Core.value61_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host61 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host61).trans Erdos23Certificate103R1H8Core.value61_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host61 = 8544970077099307995052800 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host61).trans Erdos23Certificate103R1H8Core.value61_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host61 = -2465127356460329714342400 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host61).trans Erdos23Certificate103R1H8Core.value61_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host61 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host61).trans Erdos23Certificate103R1H8Core.value61_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host61 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host61).trans Erdos23Certificate103R1H8Core.value61_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host61 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host61).trans Erdos23Certificate103R1H8Core.value61_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host61 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host61).trans Erdos23Certificate103R1H8Core.value61_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host61 = -3728635714530083547158400 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host61).trans Erdos23Certificate103R1H8Core.value61_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host61 = 5063273567443110660499200 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host61).trans Erdos23Certificate103R1H8Core.value61_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host61 = 391669813490539457442240 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host61).trans Erdos23Certificate103R1H8Core.value61_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host61 = 292742586263629927163520 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host61).trans Erdos23Certificate103R1H8Core.value61_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host61 = 149841521357080084692480 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host61).trans Erdos23Certificate103R1H8Core.value61_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host61 = -18586626734168933683325760 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host61).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked62 : score (matrix 8 0x8108b) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host62 = matrix 8 0x8108b :=
    padded_eq 0x8108b Erdos23Certificate103R1H8Core.padding62 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host62 = -19497738689280000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host62).trans Erdos23Certificate103R1H8Core.value62_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host62 = 457649946624000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host62).trans Erdos23Certificate103R1H8Core.value62_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host62 = 359646902688000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host62).trans Erdos23Certificate103R1H8Core.value62_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host62 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host62).trans Erdos23Certificate103R1H8Core.value62_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host62 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host62).trans Erdos23Certificate103R1H8Core.value62_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host62 = -648262887171827429673600 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host62).trans Erdos23Certificate103R1H8Core.value62_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host62 = 188518846705934961888000 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host62).trans Erdos23Certificate103R1H8Core.value62_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host62 = 3874236587640355529260800 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host62).trans Erdos23Certificate103R1H8Core.value62_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host62 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host62).trans Erdos23Certificate103R1H8Core.value62_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host62 = 791933132822810381539200 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host62).trans Erdos23Certificate103R1H8Core.value62_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host62 = -930133138422164857171200 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host62).trans Erdos23Certificate103R1H8Core.value62_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host62 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host62).trans Erdos23Certificate103R1H8Core.value62_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host62 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host62).trans Erdos23Certificate103R1H8Core.value62_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host62 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host62).trans Erdos23Certificate103R1H8Core.value62_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host62 = -752557961846384148691200 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host62).trans Erdos23Certificate103R1H8Core.value62_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host62 = 11873219589269971324084800 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host62).trans Erdos23Certificate103R1H8Core.value62_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host62 = 49273843902344082950400 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host62).trans Erdos23Certificate103R1H8Core.value62_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host62 = 363020821706133160562880 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host62).trans Erdos23Certificate103R1H8Core.value62_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host62 = 758335459160361241084320 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host62).trans Erdos23Certificate103R1H8Core.value62_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host62 = 3054623817145585517520000 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host62).trans Erdos23Certificate103R1H8Core.value62_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host62 = -58233729054880236645600 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host62).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked63 : score (matrix 8 0x208108b) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host63 = matrix 8 0x208108b :=
    padded_eq 0x208108b Erdos23Certificate103R1H8Core.padding63 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host63 = -12755171394316800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host63).trans Erdos23Certificate103R1H8Core.value63_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host63 = 369640341504000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host63).trans Erdos23Certificate103R1H8Core.value63_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host63 = 1328675517600000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host63).trans Erdos23Certificate103R1H8Core.value63_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host63 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host63).trans Erdos23Certificate103R1H8Core.value63_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host63 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host63).trans Erdos23Certificate103R1H8Core.value63_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host63 = 3515221154184306334224000 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host63).trans Erdos23Certificate103R1H8Core.value63_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host63 = -2932230183951170788185600 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host63).trans Erdos23Certificate103R1H8Core.value63_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host63 = 1053134585828915269478400 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host63).trans Erdos23Certificate103R1H8Core.value63_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host63 = -4400883636398260938028800 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host63).trans Erdos23Certificate103R1H8Core.value63_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host63 = 5684042273492125858809600 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host63).trans Erdos23Certificate103R1H8Core.value63_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host63 = 1271513476705163613120000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host63).trans Erdos23Certificate103R1H8Core.value63_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host63 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host63).trans Erdos23Certificate103R1H8Core.value63_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host63 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host63).trans Erdos23Certificate103R1H8Core.value63_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host63 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host63).trans Erdos23Certificate103R1H8Core.value63_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host63 = -1103413416228560646052800 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host63).trans Erdos23Certificate103R1H8Core.value63_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host63 = 9484894372265315509651200 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host63).trans Erdos23Certificate103R1H8Core.value63_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host63 = -4364208972561942268473600 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host63).trans Erdos23Certificate103R1H8Core.value63_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host63 = 192232632033248479206720 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host63).trans Erdos23Certificate103R1H8Core.value63_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host63 = -12752624463295889417760 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host63).trans Erdos23Certificate103R1H8Core.value63_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host63 = 2611004013028594732349760 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host63).trans Erdos23Certificate103R1H8Core.value63_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host63 = -58301861278360733318880 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host63).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked64 : score (matrix 8 0x408108b) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host64 = matrix 8 0x408108b :=
    padded_eq 0x408108b Erdos23Certificate103R1H8Core.padding64 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host64 = -16747958757427200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host64).trans Erdos23Certificate103R1H8Core.value64_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host64 = 371840581632000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host64).trans Erdos23Certificate103R1H8Core.value64_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host64 = -260749699296000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host64).trans Erdos23Certificate103R1H8Core.value64_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host64 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host64).trans Erdos23Certificate103R1H8Core.value64_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host64 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host64).trans Erdos23Certificate103R1H8Core.value64_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host64 = -764067352421192940384000 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host64).trans Erdos23Certificate103R1H8Core.value64_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host64 = -2149847741573605006732800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host64).trans Erdos23Certificate103R1H8Core.value64_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host64 = 7639614100988951642899200 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host64).trans Erdos23Certificate103R1H8Core.value64_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host64 = -5208313175023424891270400 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host64).trans Erdos23Certificate103R1H8Core.value64_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host64 = 7162297704223519801881600 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host64).trans Erdos23Certificate103R1H8Core.value64_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host64 = -3622191246073136966515200 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host64).trans Erdos23Certificate103R1H8Core.value64_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host64 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host64).trans Erdos23Certificate103R1H8Core.value64_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host64 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host64).trans Erdos23Certificate103R1H8Core.value64_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host64 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host64).trans Erdos23Certificate103R1H8Core.value64_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host64 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host64).trans Erdos23Certificate103R1H8Core.value64_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host64 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host64).trans Erdos23Certificate103R1H8Core.value64_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host64 = 11504304407955488183462400 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host64).trans Erdos23Certificate103R1H8Core.value64_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host64 = 324222417998497403477760 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host64).trans Erdos23Certificate103R1H8Core.value64_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host64 = 831988449098621815191840 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host64).trans Erdos23Certificate103R1H8Core.value64_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host64 = 860548365100206737892480 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host64).trans Erdos23Certificate103R1H8Core.value64_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host64 = -58311944817274220097120 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host64).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked65 : score (matrix 8 0x808108b) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host65 = matrix 8 0x808108b :=
    padded_eq 0x808108b Erdos23Certificate103R1H8Core.padding65 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host65 = -14123935607270400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host65).trans Erdos23Certificate103R1H8Core.value65_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host65 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host65).trans Erdos23Certificate103R1H8Core.value65_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host65 = 1314658447872000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host65).trans Erdos23Certificate103R1H8Core.value65_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host65 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host65).trans Erdos23Certificate103R1H8Core.value65_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host65 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host65).trans Erdos23Certificate103R1H8Core.value65_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host65 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host65).trans Erdos23Certificate103R1H8Core.value65_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host65 = -16687709419792056946848000 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host65).trans Erdos23Certificate103R1H8Core.value65_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host65 = -1139993433505686912076800 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host65).trans Erdos23Certificate103R1H8Core.value65_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host65 = 3661430840805244601606400 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host65).trans Erdos23Certificate103R1H8Core.value65_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host65 = 22084163423229719834236800 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host65).trans Erdos23Certificate103R1H8Core.value65_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host65 = 14734483696638255883334400 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host65).trans Erdos23Certificate103R1H8Core.value65_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host65 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host65).trans Erdos23Certificate103R1H8Core.value65_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host65 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host65).trans Erdos23Certificate103R1H8Core.value65_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host65 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host65).trans Erdos23Certificate103R1H8Core.value65_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host65 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host65).trans Erdos23Certificate103R1H8Core.value65_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host65 = -19632710452202960316048000 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host65).trans Erdos23Certificate103R1H8Core.value65_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host65 = 2683129932639141203750400 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host65).trans Erdos23Certificate103R1H8Core.value65_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host65 = 241428906165938048890560 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host65).trans Erdos23Certificate103R1H8Core.value65_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host65 = -84390653425907922878880 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host65).trans Erdos23Certificate103R1H8Core.value65_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host65 = 256724099698721941590720 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host65).trans Erdos23Certificate103R1H8Core.value65_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host65 = -6692720219147990584442400 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host65).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked66 : score (matrix 8 0x408b) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host66 = matrix 8 0x408b :=
    padded_eq 0x408b Erdos23Certificate103R1H8Core.padding66 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host66 = -26070157195430400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host66).trans Erdos23Certificate103R1H8Core.value66_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host66 = 974706376704000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host66).trans Erdos23Certificate103R1H8Core.value66_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host66 = -307249837824000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host66).trans Erdos23Certificate103R1H8Core.value66_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host66 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host66).trans Erdos23Certificate103R1H8Core.value66_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host66 = -1048485084576000000000000 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host66).trans Erdos23Certificate103R1H8Core.value66_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host66 = 11193521855906209189593600 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host66).trans Erdos23Certificate103R1H8Core.value66_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host66 = -665259713922146470099200 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host66).trans Erdos23Certificate103R1H8Core.value66_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host66 = 5505679249659470480947200 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host66).trans Erdos23Certificate103R1H8Core.value66_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host66 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host66).trans Erdos23Certificate103R1H8Core.value66_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host66 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host66).trans Erdos23Certificate103R1H8Core.value66_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host66 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host66).trans Erdos23Certificate103R1H8Core.value66_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host66 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host66).trans Erdos23Certificate103R1H8Core.value66_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host66 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host66).trans Erdos23Certificate103R1H8Core.value66_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host66 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host66).trans Erdos23Certificate103R1H8Core.value66_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host66 = -3016332853546361824473600 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host66).trans Erdos23Certificate103R1H8Core.value66_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host66 = 2639924421809007526905600 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host66).trans Erdos23Certificate103R1H8Core.value66_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host66 = 1981476456533801853811200 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host66).trans Erdos23Certificate103R1H8Core.value66_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host66 = 1174566106561570067637120 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host66).trans Erdos23Certificate103R1H8Core.value66_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host66 = 3067952656574829407109120 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host66).trans Erdos23Certificate103R1H8Core.value66_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host66 = 4511508857746250147343360 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host66).trans Erdos23Certificate103R1H8Core.value66_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host66 = -58148703803769621225600 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host66).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked67 : score (matrix 8 0x8408b) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host67 = matrix 8 0x8408b :=
    padded_eq 0x8408b Erdos23Certificate103R1H8Core.padding67 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host67 = -18410320991923200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host67).trans Erdos23Certificate103R1H8Core.value67_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host67 = 250827374592000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host67).trans Erdos23Certificate103R1H8Core.value67_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host67 = 889701169536000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host67).trans Erdos23Certificate103R1H8Core.value67_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host67 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host67).trans Erdos23Certificate103R1H8Core.value67_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host67 = -1408598387712000000000000 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host67).trans Erdos23Certificate103R1H8Core.value67_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host67 = -1589624710614715101696000 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host67).trans Erdos23Certificate103R1H8Core.value67_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host67 = 7903442511768553864358400 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host67).trans Erdos23Certificate103R1H8Core.value67_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host67 = 10684082106021972549888000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host67).trans Erdos23Certificate103R1H8Core.value67_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host67 = -6988567956192079165555200 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host67).trans Erdos23Certificate103R1H8Core.value67_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host67 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host67).trans Erdos23Certificate103R1H8Core.value67_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host67 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host67).trans Erdos23Certificate103R1H8Core.value67_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host67 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host67).trans Erdos23Certificate103R1H8Core.value67_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host67 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host67).trans Erdos23Certificate103R1H8Core.value67_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host67 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host67).trans Erdos23Certificate103R1H8Core.value67_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host67 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host67).trans Erdos23Certificate103R1H8Core.value67_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host67 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host67).trans Erdos23Certificate103R1H8Core.value67_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host67 = -1891894119061235548723200 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host67).trans Erdos23Certificate103R1H8Core.value67_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host67 = 1762778952806445484375680 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host67).trans Erdos23Certificate103R1H8Core.value67_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host67 = 2808979049598268488387840 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host67).trans Erdos23Certificate103R1H8Core.value67_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host67 = 5931066511393411681044480 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host67).trans Erdos23Certificate103R1H8Core.value67_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host67 = -58128489786577747920000 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host67).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked68 : score (matrix 8 0x10408b) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host68 = matrix 8 0x10408b :=
    padded_eq 0x10408b Erdos23Certificate103R1H8Core.padding68 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host68 = -18889301609510400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host68).trans Erdos23Certificate103R1H8Core.value68_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host68 = 499454509056000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host68).trans Erdos23Certificate103R1H8Core.value68_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host68 = 1481002500000000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host68).trans Erdos23Certificate103R1H8Core.value68_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host68 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host68).trans Erdos23Certificate103R1H8Core.value68_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host68 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host68).trans Erdos23Certificate103R1H8Core.value68_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host68 = -2255030512609711640784000 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host68).trans Erdos23Certificate103R1H8Core.value68_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host68 = 9791098440665296829702400 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host68).trans Erdos23Certificate103R1H8Core.value68_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host68 = 4498478329478277056140800 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host68).trans Erdos23Certificate103R1H8Core.value68_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host68 = -4135337585871741847958400 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host68).trans Erdos23Certificate103R1H8Core.value68_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host68 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host68).trans Erdos23Certificate103R1H8Core.value68_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host68 = 6924560459722036167398400 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host68).trans Erdos23Certificate103R1H8Core.value68_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host68 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host68).trans Erdos23Certificate103R1H8Core.value68_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host68 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host68).trans Erdos23Certificate103R1H8Core.value68_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host68 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host68).trans Erdos23Certificate103R1H8Core.value68_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host68 = -4207565386034921671267200 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host68).trans Erdos23Certificate103R1H8Core.value68_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host68 = 2928031017641315509651200 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host68).trans Erdos23Certificate103R1H8Core.value68_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host68 = 924046762321988531193600 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host68).trans Erdos23Certificate103R1H8Core.value68_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host68 = -199480391777322657920640 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host68).trans Erdos23Certificate103R1H8Core.value68_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host68 = -229137825826451268758880 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host68).trans Erdos23Certificate103R1H8Core.value68_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host68 = 2811004489642637682280320 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host68).trans Erdos23Certificate103R1H8Core.value68_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host68 = -58176803102997310322400 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host68).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked69 : score (matrix 8 0x410408b) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host69 = matrix 8 0x410408b :=
    padded_eq 0x410408b Erdos23Certificate103R1H8Core.padding69 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host69 = -11066254193894400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host69).trans Erdos23Certificate103R1H8Core.value69_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host69 = -4400480256000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host69).trans Erdos23Certificate103R1H8Core.value69_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host69 = 3897968256000000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host69).trans Erdos23Certificate103R1H8Core.value69_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host69 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host69).trans Erdos23Certificate103R1H8Core.value69_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host69 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host69).trans Erdos23Certificate103R1H8Core.value69_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host69 = -2092875498865519488441600 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host69).trans Erdos23Certificate103R1H8Core.value69_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host69 = 9150365271870037482624000 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host69).trans Erdos23Certificate103R1H8Core.value69_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host69 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host69).trans Erdos23Certificate103R1H8Core.value69_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host69 = -3173650113412098475027200 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host69).trans Erdos23Certificate103R1H8Core.value69_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host69 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host69).trans Erdos23Certificate103R1H8Core.value69_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host69 = -2743062477347996939520000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host69).trans Erdos23Certificate103R1H8Core.value69_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host69 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host69).trans Erdos23Certificate103R1H8Core.value69_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host69 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host69).trans Erdos23Certificate103R1H8Core.value69_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host69 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host69).trans Erdos23Certificate103R1H8Core.value69_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host69 = -5156593749652591093555200 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host69).trans Erdos23Certificate103R1H8Core.value69_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host69 = 1853075457969803273779200 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host69).trans Erdos23Certificate103R1H8Core.value69_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host69 = 8293850389297932166656000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host69).trans Erdos23Certificate103R1H8Core.value69_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host69 = -72025007563868219531520 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host69).trans Erdos23Certificate103R1H8Core.value69_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host69 = 669533897583405150416640 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host69).trans Erdos23Certificate103R1H8Core.value69_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host69 = 385887184029732553238400 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host69).trans Erdos23Certificate103R1H8Core.value69_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host69 = -58181064241563589361280 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host69).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked70 : score (matrix 8 0x810408b) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host70 = matrix 8 0x810408b :=
    padded_eq 0x810408b Erdos23Certificate103R1H8Core.padding70 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host70 = -15059041557004800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host70).trans Erdos23Certificate103R1H8Core.value70_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host70 = 371840581632000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host70).trans Erdos23Certificate103R1H8Core.value70_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host70 = 1777251657024000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host70).trans Erdos23Certificate103R1H8Core.value70_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host70 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host70).trans Erdos23Certificate103R1H8Core.value70_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host70 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host70).trans Erdos23Certificate103R1H8Core.value70_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host70 = -1584964682184973799596800 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host70).trans Erdos23Certificate103R1H8Core.value70_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host70 = 9321991721922158180294400 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host70).trans Erdos23Certificate103R1H8Core.value70_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host70 = -3765688450293944378534400 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host70).trans Erdos23Certificate103R1H8Core.value70_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host70 = 3991861480476171549628800 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host70).trans Erdos23Certificate103R1H8Core.value70_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host70 = -8246718017325923701190400 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host70).trans Erdos23Certificate103R1H8Core.value70_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host70 = 5987018795230539503193600 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host70).trans Erdos23Certificate103R1H8Core.value70_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host70 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host70).trans Erdos23Certificate103R1H8Core.value70_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host70 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host70).trans Erdos23Certificate103R1H8Core.value70_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host70 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host70).trans Erdos23Certificate103R1H8Core.value70_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host70 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host70).trans Erdos23Certificate103R1H8Core.value70_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host70 = -9944816027989869779400000 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host70).trans Erdos23Certificate103R1H8Core.value70_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host70 = 1299244817233988531193600 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host70).trans Erdos23Certificate103R1H8Core.value70_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host70 = 310710897834195914705280 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host70).trans Erdos23Certificate103R1H8Core.value70_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host70 = 756218284447850680410720 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host70).trans Erdos23Certificate103R1H8Core.value70_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host70 = 140836401965248479928320 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host70).trans Erdos23Certificate103R1H8Core.value70_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host70 = -14644254097033358819366880 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host70).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked71 : score (matrix 8 0x13) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host71 = matrix 8 0x13 :=
    padded_eq 0x13 Erdos23Certificate103R1H8Core.padding71 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host71 = -36716663171174400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host71).trans Erdos23Certificate103R1H8Core.value71_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host71 = 5025348452352000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host71).trans Erdos23Certificate103R1H8Core.value71_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host71 = 0 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host71).trans Erdos23Certificate103R1H8Core.value71_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host71 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host71).trans Erdos23Certificate103R1H8Core.value71_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host71 = 8042904940992000000000000 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host71).trans Erdos23Certificate103R1H8Core.value71_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host71 = -13494865438184348841753600 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host71).trans Erdos23Certificate103R1H8Core.value71_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host71 = 26766520330054605533913600 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host71).trans Erdos23Certificate103R1H8Core.value71_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host71 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host71).trans Erdos23Certificate103R1H8Core.value71_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host71 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host71).trans Erdos23Certificate103R1H8Core.value71_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host71 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host71).trans Erdos23Certificate103R1H8Core.value71_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host71 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host71).trans Erdos23Certificate103R1H8Core.value71_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host71 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host71).trans Erdos23Certificate103R1H8Core.value71_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host71 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host71).trans Erdos23Certificate103R1H8Core.value71_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host71 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host71).trans Erdos23Certificate103R1H8Core.value71_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host71 = 4842485291879968780512000 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host71).trans Erdos23Certificate103R1H8Core.value71_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host71 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host71).trans Erdos23Certificate103R1H8Core.value71_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host71 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host71).trans Erdos23Certificate103R1H8Core.value71_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host71 = -693633172974842724433920 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host71).trans Erdos23Certificate103R1H8Core.value71_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host71 = 1189223640189783647827200 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host71).trans Erdos23Certificate103R1H8Core.value71_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host71 = 4980488101030480125542400 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host71).trans Erdos23Certificate103R1H8Core.value71_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host71 = -58191025834753478392320 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host71).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked72 : score (matrix 8 0x113) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host72 = matrix 8 0x113 :=
    padded_eq 0x113 Erdos23Certificate103R1H8Core.padding72 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host72 = -34374883697280000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host72).trans Erdos23Certificate103R1H8Core.value72_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host72 = 2290449973248000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host72).trans Erdos23Certificate103R1H8Core.value72_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host72 = -592179998688000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host72).trans Erdos23Certificate103R1H8Core.value72_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host72 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host72).trans Erdos23Certificate103R1H8Core.value72_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host72 = -688371781440000000000000 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host72).trans Erdos23Certificate103R1H8Core.value72_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host72 = 3262688220722045138611200 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host72).trans Erdos23Certificate103R1H8Core.value72_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host72 = 4227559079618771445196800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host72).trans Erdos23Certificate103R1H8Core.value72_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host72 = 7201783698440350528627200 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host72).trans Erdos23Certificate103R1H8Core.value72_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host72 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host72).trans Erdos23Certificate103R1H8Core.value72_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host72 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host72).trans Erdos23Certificate103R1H8Core.value72_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host72 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host72).trans Erdos23Certificate103R1H8Core.value72_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host72 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host72).trans Erdos23Certificate103R1H8Core.value72_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host72 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host72).trans Erdos23Certificate103R1H8Core.value72_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host72 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host72).trans Erdos23Certificate103R1H8Core.value72_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host72 = 10296882945336637022083200 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host72).trans Erdos23Certificate103R1H8Core.value72_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host72 = 2083558999423779753825600 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host72).trans Erdos23Certificate103R1H8Core.value72_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host72 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host72).trans Erdos23Certificate103R1H8Core.value72_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host72 = 189355142013093749637120 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host72).trans Erdos23Certificate103R1H8Core.value72_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host72 = 2410786569273928471627200 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host72).trans Erdos23Certificate103R1H8Core.value72_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host72 = 3634210014458484045404160 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host72).trans Erdos23Certificate103R1H8Core.value72_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host72 = -58160834872909844987520 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host72).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked73 : score (matrix 8 0x2113) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host73 = matrix 8 0x2113 :=
    padded_eq 0x2113 Erdos23Certificate103R1H8Core.padding73 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host73 = -28283377367808000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host73).trans Erdos23Certificate103R1H8Core.value73_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host73 = 1091319103488000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host73).trans Erdos23Certificate103R1H8Core.value73_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host73 = 5450487744000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host73).trans Erdos23Certificate103R1H8Core.value73_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host73 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host73).trans Erdos23Certificate103R1H8Core.value73_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host73 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host73).trans Erdos23Certificate103R1H8Core.value73_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host73 = 13741078992838102080000 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host73).trans Erdos23Certificate103R1H8Core.value73_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host73 = -4408105109636935278201600 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host73).trans Erdos23Certificate103R1H8Core.value73_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host73 = -3100397307884700713625600 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host73).trans Erdos23Certificate103R1H8Core.value73_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host73 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host73).trans Erdos23Certificate103R1H8Core.value73_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host73 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host73).trans Erdos23Certificate103R1H8Core.value73_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host73 = 7168598279135076160627200 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host73).trans Erdos23Certificate103R1H8Core.value73_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host73 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host73).trans Erdos23Certificate103R1H8Core.value73_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host73 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host73).trans Erdos23Certificate103R1H8Core.value73_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host73 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host73).trans Erdos23Certificate103R1H8Core.value73_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host73 = -2233254118179883267574400 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host73).trans Erdos23Certificate103R1H8Core.value73_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host73 = 26244984397370373096278400 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host73).trans Erdos23Certificate103R1H8Core.value73_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host73 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host73).trans Erdos23Certificate103R1H8Core.value73_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host73 = -58426025386180940759040 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host73).trans Erdos23Certificate103R1H8Core.value73_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host73 = 325858063497746608123200 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host73).trans Erdos23Certificate103R1H8Core.value73_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host73 = 3175468809475088995482240 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host73).trans Erdos23Certificate103R1H8Core.value73_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host73 = -58139709192577237569600 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host73).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked74 : score (matrix 8 0x82113) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host74 = matrix 8 0x82113 :=
    padded_eq 0x82113 Erdos23Certificate103R1H8Core.padding74 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host74 = -21992305377254400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host74).trans Erdos23Certificate103R1H8Core.value74_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host74 = 415845384192000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host74).trans Erdos23Certificate103R1H8Core.value74_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host74 = 1045780876896000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host74).trans Erdos23Certificate103R1H8Core.value74_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host74 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host74).trans Erdos23Certificate103R1H8Core.value74_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host74 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host74).trans Erdos23Certificate103R1H8Core.value74_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host74 = -1903798562906465554003200 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host74).trans Erdos23Certificate103R1H8Core.value74_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host74 = 28171415071355187143808000 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host74).trans Erdos23Certificate103R1H8Core.value74_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host74 = 2791127721231969546758400 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host74).trans Erdos23Certificate103R1H8Core.value74_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host74 = -2493887519983424891270400 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host74).trans Erdos23Certificate103R1H8Core.value74_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host74 = 161321230459013325638400 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host74).trans Erdos23Certificate103R1H8Core.value74_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host74 = 6137719989042465723571200 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host74).trans Erdos23Certificate103R1H8Core.value74_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host74 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host74).trans Erdos23Certificate103R1H8Core.value74_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host74 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host74).trans Erdos23Certificate103R1H8Core.value74_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host74 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host74).trans Erdos23Certificate103R1H8Core.value74_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host74 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host74).trans Erdos23Certificate103R1H8Core.value74_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host74 = -14733323915673810922300800 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host74).trans Erdos23Certificate103R1H8Core.value74_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host74 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host74).trans Erdos23Certificate103R1H8Core.value74_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host74 = 316382558206736321372160 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host74).trans Erdos23Certificate103R1H8Core.value74_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host74 = 534394934282774928823200 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host74).trans Erdos23Certificate103R1H8Core.value74_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host74 = 1491109150776942471434880 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host74).trans Erdos23Certificate103R1H8Core.value74_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host74 = -58218459375011906168160 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host74).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checkedWindow60 (i : Fin 15) :
    score (matrix 8 (FlagHosts8.masks8[60 + i.val]?.getD 0)) < 0 := by
  fin_cases i
  · exact checked60
  · exact checked61
  · exact checked62
  · exact checked63
  · exact checked64
  · exact checked65
  · exact checked66
  · exact checked67
  · exact checked68
  · exact checked69
  · exact checked70
  · exact checked71
  · exact checked72
  · exact checked73
  · exact checked74
end Erdos23Certificate103R1H8
