import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8CoreHost105
import Erdos23Certificate103R1H8CoreHost106
import Erdos23Certificate103R1H8CoreHost107
import Erdos23Certificate103R1H8CoreHost108
import Erdos23Certificate103R1H8CoreHost109
import Erdos23Certificate103R1H8CoreHost110
import Erdos23Certificate103R1H8CoreHost111
import Erdos23Certificate103R1H8CoreHost112
import Erdos23Certificate103R1H8CoreHost113
import Erdos23Certificate103R1H8CoreTaggedHost114
import Erdos23Certificate103R1H8CoreTaggedHost115
import Erdos23Certificate103R1H8CoreTaggedHost116
import Erdos23Certificate103R1H8CoreTaggedHost117
import Erdos23Certificate103R1H8CoreTaggedHost118
import Erdos23Certificate103R1H8CoreTaggedHost119

namespace Erdos23Certificate103R1H8
open Erdos23Enumeration
set_option maxHeartbeats 400000
set_option maxRecDepth 12000

theorem checked105 : score (matrix 8 0x66113) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host105 = matrix 8 0x66113 :=
    padded_eq 0x66113 Erdos23Certificate103R1H8Core.padding105 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host105 = -6071023469030400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host105).trans Erdos23Certificate103R1H8Core.value105_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host105 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host105).trans Erdos23Certificate103R1H8Core.value105_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host105 = -294213636864000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host105).trans Erdos23Certificate103R1H8Core.value105_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host105 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host105).trans Erdos23Certificate103R1H8Core.value105_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host105 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host105).trans Erdos23Certificate103R1H8Core.value105_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host105 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host105).trans Erdos23Certificate103R1H8Core.value105_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host105 = -16140269121074074758182400 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host105).trans Erdos23Certificate103R1H8Core.value105_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host105 = 1066199193371913506611200 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host105).trans Erdos23Certificate103R1H8Core.value105_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host105 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host105).trans Erdos23Certificate103R1H8Core.value105_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host105 = 1258224060401299368633600 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host105).trans Erdos23Certificate103R1H8Core.value105_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host105 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host105).trans Erdos23Certificate103R1H8Core.value105_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host105 = 22807346989513283681379840 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host105).trans Erdos23Certificate103R1H8Core.value105_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host105 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host105).trans Erdos23Certificate103R1H8Core.value105_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host105 = -1322511242927165505129600 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host105).trans Erdos23Certificate103R1H8Core.value105_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host105 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host105).trans Erdos23Certificate103R1H8Core.value105_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host105 = -4172352646043384542137600 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host105).trans Erdos23Certificate103R1H8Core.value105_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host105 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host105).trans Erdos23Certificate103R1H8Core.value105_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host105 = 2298516763317681886692480 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host105).trans Erdos23Certificate103R1H8Core.value105_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host105 = -89544086625100677145920 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host105).trans Erdos23Certificate103R1H8Core.value105_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host105 = 601448194371477156483840 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host105).trans Erdos23Certificate103R1H8Core.value105_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host105 = -58179001588469882794560 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host105).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked106 : score (matrix 8 0x266113) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host106 = matrix 8 0x266113 :=
    padded_eq 0x266113 Erdos23Certificate103R1H8Core.padding106 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host106 = -4724766789350400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host106).trans Erdos23Certificate103R1H8Core.value106_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host106 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host106).trans Erdos23Certificate103R1H8Core.value106_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host106 = -296796548544000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host106).trans Erdos23Certificate103R1H8Core.value106_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host106 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host106).trans Erdos23Certificate103R1H8Core.value106_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host106 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host106).trans Erdos23Certificate103R1H8Core.value106_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host106 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host106).trans Erdos23Certificate103R1H8Core.value106_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host106 = -3499172022997565625542400 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host106).trans Erdos23Certificate103R1H8Core.value106_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host106 = 1267982042289059019859200 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host106).trans Erdos23Certificate103R1H8Core.value106_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host106 = 12802043900127482115595200 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host106).trans Erdos23Certificate103R1H8Core.value106_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host106 = -10937967105267062106796800 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host106).trans Erdos23Certificate103R1H8Core.value106_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host106 = -8167677690445791994022400 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host106).trans Erdos23Certificate103R1H8Core.value106_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host106 = 9443814731659528313218560 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host106).trans Erdos23Certificate103R1H8Core.value106_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host106 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host106).trans Erdos23Certificate103R1H8Core.value106_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host106 = -555649094735586374860800 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host106).trans Erdos23Certificate103R1H8Core.value106_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host106 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host106).trans Erdos23Certificate103R1H8Core.value106_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host106 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host106).trans Erdos23Certificate103R1H8Core.value106_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host106 = 2000421702197314766726400 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host106).trans Erdos23Certificate103R1H8Core.value106_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host106 = 3392049441937322859960960 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host106).trans Erdos23Certificate103R1H8Core.value106_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host106 = -247131523844497884303360 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host106).trans Erdos23Certificate103R1H8Core.value106_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host106 = -535335677274394886131200 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host106).trans Erdos23Certificate103R1H8Core.value106_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host106 = -58184634248591796296640 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host106).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked107 : score (matrix 8 0x866113) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host107 = matrix 8 0x866113 :=
    padded_eq 0x866113 Erdos23Certificate103R1H8Core.padding107 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host107 = -403766631475200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host107).trans Erdos23Certificate103R1H8Core.value107_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host107 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host107).trans Erdos23Certificate103R1H8Core.value107_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host107 = 590574108960000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host107).trans Erdos23Certificate103R1H8Core.value107_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host107 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host107).trans Erdos23Certificate103R1H8Core.value107_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host107 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host107).trans Erdos23Certificate103R1H8Core.value107_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host107 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host107).trans Erdos23Certificate103R1H8Core.value107_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host107 = -3064675082179960132934400 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host107).trans Erdos23Certificate103R1H8Core.value107_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host107 = -5556842191330868330496000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host107).trans Erdos23Certificate103R1H8Core.value107_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host107 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host107).trans Erdos23Certificate103R1H8Core.value107_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host107 = 2580830724873561805036800 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host107).trans Erdos23Certificate103R1H8Core.value107_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host107 = 5636268347892045582182400 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host107).trans Erdos23Certificate103R1H8Core.value107_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host107 = 4798939290650925778022400 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host107).trans Erdos23Certificate103R1H8Core.value107_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host107 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host107).trans Erdos23Certificate103R1H8Core.value107_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host107 = -896201798044871935584000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host107).trans Erdos23Certificate103R1H8Core.value107_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host107 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host107).trans Erdos23Certificate103R1H8Core.value107_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host107 = 2507394351376551042921600 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host107).trans Erdos23Certificate103R1H8Core.value107_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host107 = -3591785944621089102585600 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host107).trans Erdos23Certificate103R1H8Core.value107_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host107 = 389676466837261278362880 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host107).trans Erdos23Certificate103R1H8Core.value107_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host107 = -84795742865966999448960 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host107).trans Erdos23Certificate103R1H8Core.value107_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host107 = -2963884453709210874682560 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host107).trans Erdos23Certificate103R1H8Core.value107_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host107 = -58268553636821889205440 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host107).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked108 : score (matrix 8 0x1866113) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host108 = matrix 8 0x1866113 :=
    padded_eq 0x1866113 Erdos23Certificate103R1H8Core.padding108 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host108 = 2530037325772800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host108).trans Erdos23Certificate103R1H8Core.value108_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host108 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host108).trans Erdos23Certificate103R1H8Core.value108_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host108 = -672183894528000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host108).trans Erdos23Certificate103R1H8Core.value108_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host108 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host108).trans Erdos23Certificate103R1H8Core.value108_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host108 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host108).trans Erdos23Certificate103R1H8Core.value108_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host108 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host108).trans Erdos23Certificate103R1H8Core.value108_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host108 = -16600730347385697095654400 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host108).trans Erdos23Certificate103R1H8Core.value108_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host108 = -2167668933268940466048000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host108).trans Erdos23Certificate103R1H8Core.value108_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host108 = 1052385973414356696652800 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host108).trans Erdos23Certificate103R1H8Core.value108_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host108 = -15321534097534082427456000 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host108).trans Erdos23Certificate103R1H8Core.value108_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host108 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host108).trans Erdos23Certificate103R1H8Core.value108_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host108 = 2149142089537017139968000 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host108).trans Erdos23Certificate103R1H8Core.value108_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host108 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host108).trans Erdos23Certificate103R1H8Core.value108_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host108 = 28381912636205399303520000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host108).trans Erdos23Certificate103R1H8Core.value108_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host108 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host108).trans Erdos23Certificate103R1H8Core.value108_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host108 = 3087090989990003626905600 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host108).trans Erdos23Certificate103R1H8Core.value108_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host108 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host108).trans Erdos23Certificate103R1H8Core.value108_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host108 = -1234465505648921801852160 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host108).trans Erdos23Certificate103R1H8Core.value108_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host108 = 495590228886307864930560 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host108).trans Erdos23Certificate103R1H8Core.value108_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host108 = -1757948778059353541157120 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host108).trans Erdos23Certificate103R1H8Core.value108_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host108 = -58372312619110700190720 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host108).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked109 : score (matrix 8 0x8066113) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host109 = matrix 8 0x8066113 :=
    padded_eq 0x8066113 Erdos23Certificate103R1H8Core.padding109 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host109 = -4361709951129600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host109).trans Erdos23Certificate103R1H8Core.value109_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host109 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host109).trans Erdos23Certificate103R1H8Core.value109_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host109 = -213154777728000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host109).trans Erdos23Certificate103R1H8Core.value109_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host109 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host109).trans Erdos23Certificate103R1H8Core.value109_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host109 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host109).trans Erdos23Certificate103R1H8Core.value109_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host109 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host109).trans Erdos23Certificate103R1H8Core.value109_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host109 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host109).trans Erdos23Certificate103R1H8Core.value109_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host109 = -9233714487475626218841600 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host109).trans Erdos23Certificate103R1H8Core.value109_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host109 = 1138308417051894146822400 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host109).trans Erdos23Certificate103R1H8Core.value109_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host109 = 5501224732143590980012800 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host109).trans Erdos23Certificate103R1H8Core.value109_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host109 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host109).trans Erdos23Certificate103R1H8Core.value109_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host109 = 2887609562197420466073600 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host109).trans Erdos23Certificate103R1H8Core.value109_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host109 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host109).trans Erdos23Certificate103R1H8Core.value109_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host109 = 921233809488834494870400 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host109).trans Erdos23Certificate103R1H8Core.value109_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host109 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host109).trans Erdos23Certificate103R1H8Core.value109_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host109 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host109).trans Erdos23Certificate103R1H8Core.value109_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host109 = -1022431848728548862937600 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host109).trans Erdos23Certificate103R1H8Core.value109_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host109 = 4796943911841741202861440 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host109).trans Erdos23Certificate103R1H8Core.value109_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host109 = -174934865324880021055680 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host109).trans Erdos23Certificate103R1H8Core.value109_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host109 = -297594911589244751053440 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host109).trans Erdos23Certificate103R1H8Core.value109_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host109 = -58220409252418563247680 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host109).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked110 : score (matrix 8 0x8266113) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host110 = matrix 8 0x8266113 :=
    padded_eq 0x8266113 Erdos23Certificate103R1H8Core.padding110 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host110 = -3355739287833600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host110).trans Erdos23Certificate103R1H8Core.value110_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host110 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host110).trans Erdos23Certificate103R1H8Core.value110_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host110 = -259357290528000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host110).trans Erdos23Certificate103R1H8Core.value110_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host110 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host110).trans Erdos23Certificate103R1H8Core.value110_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host110 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host110).trans Erdos23Certificate103R1H8Core.value110_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host110 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host110).trans Erdos23Certificate103R1H8Core.value110_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host110 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host110).trans Erdos23Certificate103R1H8Core.value110_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host110 = -1490654489876687747088000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host110).trans Erdos23Certificate103R1H8Core.value110_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host110 = 1007529469943620956854400 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host110).trans Erdos23Certificate103R1H8Core.value110_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host110 = 3590851117378800844728000 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host110).trans Erdos23Certificate103R1H8Core.value110_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host110 = -5726107823416295384390400 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host110).trans Erdos23Certificate103R1H8Core.value110_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host110 = -1076390754018290189199360 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host110).trans Erdos23Certificate103R1H8Core.value110_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host110 = -3376485317505602093270400 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host110).trans Erdos23Certificate103R1H8Core.value110_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host110 = 7720101377292695646297600 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host110).trans Erdos23Certificate103R1H8Core.value110_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host110 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host110).trans Erdos23Certificate103R1H8Core.value110_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host110 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host110).trans Erdos23Certificate103R1H8Core.value110_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host110 = -329032494287748008870400 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host110).trans Erdos23Certificate103R1H8Core.value110_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host110 = 1821000535414188301634880 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host110).trans Erdos23Certificate103R1H8Core.value110_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host110 = 2698834989370074377760 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host110).trans Erdos23Certificate103R1H8Core.value110_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host110 = 1413469361502162285236160 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host110).trans Erdos23Certificate103R1H8Core.value110_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host110 = -58116760945385313689760 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host110).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked111 : score (matrix 8 0x313) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host111 = matrix 8 0x313 :=
    padded_eq 0x313 Erdos23Certificate103R1H8Core.padding111 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host111 = -28745894818944000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host111).trans Erdos23Certificate103R1H8Core.value111_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host111 = 429046824960000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host111).trans Erdos23Certificate103R1H8Core.value111_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host111 = 0 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host111).trans Erdos23Certificate103R1H8Core.value111_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host111 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host111).trans Erdos23Certificate103R1H8Core.value111_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host111 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host111).trans Erdos23Certificate103R1H8Core.value111_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host111 = 34518492040351799131200000 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host111).trans Erdos23Certificate103R1H8Core.value111_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host111 = 13121907478843014946080000 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host111).trans Erdos23Certificate103R1H8Core.value111_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host111 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host111).trans Erdos23Certificate103R1H8Core.value111_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host111 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host111).trans Erdos23Certificate103R1H8Core.value111_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host111 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host111).trans Erdos23Certificate103R1H8Core.value111_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host111 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host111).trans Erdos23Certificate103R1H8Core.value111_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host111 = -1892839328640000000000000 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host111).trans Erdos23Certificate103R1H8Core.value111_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host111 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host111).trans Erdos23Certificate103R1H8Core.value111_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host111 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host111).trans Erdos23Certificate103R1H8Core.value111_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host111 = -21653691850751500323576000 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host111).trans Erdos23Certificate103R1H8Core.value111_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host111 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host111).trans Erdos23Certificate103R1H8Core.value111_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host111 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host111).trans Erdos23Certificate103R1H8Core.value111_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host111 = -1283756641499885694873600 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host111).trans Erdos23Certificate103R1H8Core.value111_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host111 = -1005380404697915088696000 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host111).trans Erdos23Certificate103R1H8Core.value111_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host111 = 6454040443335405961286400 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host111).trans Erdos23Certificate103R1H8Core.value111_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host111 = -58076257043081068579200 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host111).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked112 : score (matrix 8 0x100313) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host112 = matrix 8 0x100313 :=
    padded_eq 0x100313 Erdos23Certificate103R1H8Core.padding112 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host112 = -24189653586816000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host112).trans Erdos23Certificate103R1H8Core.value112_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host112 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host112).trans Erdos23Certificate103R1H8Core.value112_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host112 = 170664858240000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host112).trans Erdos23Certificate103R1H8Core.value112_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host112 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host112).trans Erdos23Certificate103R1H8Core.value112_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host112 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host112).trans Erdos23Certificate103R1H8Core.value112_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host112 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host112).trans Erdos23Certificate103R1H8Core.value112_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host112 = 125848836812931956850816000 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host112).trans Erdos23Certificate103R1H8Core.value112_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host112 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host112).trans Erdos23Certificate103R1H8Core.value112_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host112 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host112).trans Erdos23Certificate103R1H8Core.value112_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host112 = -72801769778485204182768000 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host112).trans Erdos23Certificate103R1H8Core.value112_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host112 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host112).trans Erdos23Certificate103R1H8Core.value112_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host112 = 19141047770112000000000000 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host112).trans Erdos23Certificate103R1H8Core.value112_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host112 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host112).trans Erdos23Certificate103R1H8Core.value112_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host112 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host112).trans Erdos23Certificate103R1H8Core.value112_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host112 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host112).trans Erdos23Certificate103R1H8Core.value112_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host112 = -50895029263497356749536000 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host112).trans Erdos23Certificate103R1H8Core.value112_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host112 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host112).trans Erdos23Certificate103R1H8Core.value112_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host112 = -188193529032619897036800 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host112).trans Erdos23Certificate103R1H8Core.value112_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host112 = 562464698685611936400000 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host112).trans Erdos23Certificate103R1H8Core.value112_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host112 = 2293199184153415700342400 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host112).trans Erdos23Certificate103R1H8Core.value112_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host112 = -58432833708196341782400 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host112).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked113 : score (matrix 8 0x300313) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host113 = matrix 8 0x300313 :=
    padded_eq 0x300313 Erdos23Certificate103R1H8Core.padding113 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host113 = -17401763937484800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host113).trans Erdos23Certificate103R1H8Core.value113_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host113 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host113).trans Erdos23Certificate103R1H8Core.value113_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host113 = -1088371749312000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host113).trans Erdos23Certificate103R1H8Core.value113_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host113 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host113).trans Erdos23Certificate103R1H8Core.value113_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host113 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host113).trans Erdos23Certificate103R1H8Core.value113_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host113 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host113).trans Erdos23Certificate103R1H8Core.value113_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host113 = 5097428895589296275462400 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host113).trans Erdos23Certificate103R1H8Core.value113_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host113 = -6454378342322466706828800 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host113).trans Erdos23Certificate103R1H8Core.value113_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host113 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host113).trans Erdos23Certificate103R1H8Core.value113_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host113 = 20509237854666036628675200 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host113).trans Erdos23Certificate103R1H8Core.value113_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host113 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host113).trans Erdos23Certificate103R1H8Core.value113_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host113 = 3728888515837852430319360 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host113).trans Erdos23Certificate103R1H8Core.value113_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host113 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host113).trans Erdos23Certificate103R1H8Core.value113_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host113 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host113).trans Erdos23Certificate103R1H8Core.value113_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host113 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host113).trans Erdos23Certificate103R1H8Core.value113_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host113 = -11742308366099711188089600 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host113).trans Erdos23Certificate103R1H8Core.value113_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host113 = 6986868028694800017561600 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host113).trans Erdos23Certificate103R1H8Core.value113_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host113 = 540664645923430326155520 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host113).trans Erdos23Certificate103R1H8Core.value113_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host113 = -51004522661449073618880 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host113).trans Erdos23Certificate103R1H8Core.value113_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host113 = -183499434916510104039360 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host113).trans Erdos23Certificate103R1H8Core.value113_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host113 = -58238412085521394402560 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host113).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked114 : score (matrix 8 0x4100313) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host114 = matrix 8 0x4100313 :=
    padded_eq 0x4100313 Erdos23Certificate103R1H8Core.padding114 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host114 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags114_4, Erdos23Certificate103R1H8Core.tagsOK114_4, Erdos23Certificate103R1H8Core.tagLabelsOK114_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host114 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags114_5, Erdos23Certificate103R1H8Core.tagsOK114_5, Erdos23Certificate103R1H8Core.tagLabelsOK114_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host114 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags114_6, Erdos23Certificate103R1H8Core.tagsOK114_6, Erdos23Certificate103R1H8Core.tagLabelsOK114_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host114 = -21675852070272000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host114).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host114 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged114_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host114 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host114).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host114 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged114_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host114 = -1686021677760000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host114).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host114 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged114_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host114 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host114).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host114 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged114_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host114 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host114).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host114 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged114_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host114 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host114).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host114 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged114_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host114 = -62618409280193459977728000 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host114).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host114 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged114_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host114 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host114).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host114 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged114_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host114 = 201791564216677556077104000 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host114).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host114 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged114_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host114 = -100103599671999254875872000 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host114).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host114 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged114_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host114 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host114).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host114 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged114_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host114 = -15119274003840000000000000 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host114).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host114 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged114_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host114 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host114).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host114 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged114_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host114 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host114).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host114 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged114_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host114 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host114).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host114 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged114_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host114 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host114).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host114 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged114_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host114 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host114).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host114 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged114_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host114 = -94096764516309948518400 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host114).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host114 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged114_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host114 = -694946711653187562216000 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host114).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host114 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged114_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host114 = 142332161133870260625600 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host114).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host114 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged114_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host114 = -58303802422786026604800 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host114).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked115 : score (matrix 8 0x713) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host115 = matrix 8 0x713 :=
    padded_eq 0x713 Erdos23Certificate103R1H8Core.padding115 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host115 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags115_4, Erdos23Certificate103R1H8Core.tagsOK115_4, Erdos23Certificate103R1H8Core.tagLabelsOK115_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host115 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags115_5, Erdos23Certificate103R1H8Core.tagsOK115_5, Erdos23Certificate103R1H8Core.tagLabelsOK115_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host115 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags115_6, Erdos23Certificate103R1H8Core.tagsOK115_6, Erdos23Certificate103R1H8Core.tagLabelsOK115_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host115 = -19825188483686400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host115).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host115 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged115_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host115 = 125413687296000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host115).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host115 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged115_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host115 = -334743066432000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host115).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host115 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged115_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host115 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host115).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host115 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged115_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host115 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host115).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host115 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged115_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host115 = 9440692896456751469548800 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host115).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host115 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged115_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host115 = 9291571252674761818425600 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host115).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host115 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged115_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host115 = -4801835204052675408806400 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host115).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host115 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged115_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host115 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host115).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host115 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged115_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host115 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host115).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host115 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged115_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host115 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host115).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host115 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged115_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host115 = 2744985268477852430319360 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host115).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host115 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged115_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host115 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host115).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host115 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged115_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host115 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host115).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host115 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged115_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host115 = -3116932904318825255995200 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host115).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host115 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged115_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host115 = 2077492934014309822435200 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host115).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host115 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged115_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host115 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host115).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host115 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged115_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host115 = 321394437061293618243840 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host115).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host115 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged115_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host115 = -180875502445925543532480 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host115).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host115 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged115_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host115 = 4199908997465228624535360 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host115).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host115 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged115_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host115 = -58115687489628424825920 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host115).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked116 : score (matrix 8 0x8713) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host116 = matrix 8 0x8713 :=
    padded_eq 0x8713 Erdos23Certificate103R1H8Core.padding116 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host116 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags116_4, Erdos23Certificate103R1H8Core.tagsOK116_4, Erdos23Certificate103R1H8Core.tagLabelsOK116_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host116 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags116_5, Erdos23Certificate103R1H8Core.tagsOK116_5, Erdos23Certificate103R1H8Core.tagLabelsOK116_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host116 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags116_6, Erdos23Certificate103R1H8Core.tagsOK116_6, Erdos23Certificate103R1H8Core.tagLabelsOK116_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host116 = -9282549159936000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host116).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host116 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged116_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host116 = -6600720384000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host116).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host116 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged116_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host116 = 251516439840000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host116).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host116 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged116_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host116 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host116).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host116 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged116_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host116 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host116).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host116 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged116_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host116 = 1832844112598002444320000 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host116).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host116 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged116_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host116 = -1558506714539399384371200 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host116).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host116 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged116_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host116 = 148786016245392093235200 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host116).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host116 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged116_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host116 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host116).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host116 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged116_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host116 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host116).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host116 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged116_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host116 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host116).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host116 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged116_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host116 = 8613404411254273266243840 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host116).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host116 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged116_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host116 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host116).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host116 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged116_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host116 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host116).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host116 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged116_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host116 = 1051201818257860436025600 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host116).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host116 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged116_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host116 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host116).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host116 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged116_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host116 = -1548115943375167214630400 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host116).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host116 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged116_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host116 = -651232608877452837555840 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host116).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host116 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged116_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host116 = 89709483588547547963520 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host116).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host116 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged116_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host116 = 1001439761783466320597760 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host116).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host116 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged116_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host116 = -58103103544477328171520 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host116).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked117 : score (matrix 8 0x208713) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host117 = matrix 8 0x208713 :=
    padded_eq 0x208713 Erdos23Certificate103R1H8Core.padding117 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host117 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags117_4, Erdos23Certificate103R1H8Core.tagsOK117_4, Erdos23Certificate103R1H8Core.tagLabelsOK117_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host117 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags117_5, Erdos23Certificate103R1H8Core.tagsOK117_5, Erdos23Certificate103R1H8Core.tagLabelsOK117_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host117 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags117_6, Erdos23Certificate103R1H8Core.tagsOK117_6, Erdos23Certificate103R1H8Core.tagLabelsOK117_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host117 = 2504103131980800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host117).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host117 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged117_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host117 = -138615128064000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host117).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host117 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged117_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host117 = 662745575520000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host117).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host117 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged117_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host117 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host117).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host117 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged117_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host117 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host117).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host117 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged117_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host117 = -375466392345904123219200 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host117).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host117 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged117_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host117 = -16856660308717389587328000 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host117).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host117 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged117_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host117 = 7543978658198780722848000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host117).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host117 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged117_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host117 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host117).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host117 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged117_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host117 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host117).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host117 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged117_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host117 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host117).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host117 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged117_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host117 = 6250485199979984699750400 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host117).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host117 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged117_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host117 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host117).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host117 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged117_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host117 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host117).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host117 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged117_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host117 = -4316118231672395731886400 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host117).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host117 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged117_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host117 = 1028302643034300795897600 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host117).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host117 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged117_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host117 = 6241375107056431481472000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host117).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host117 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged117_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host117 = -1030956804568762904563200 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host117).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host117 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged117_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host117 = 914770979641019271162240 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host117).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host117 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged117_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host117 = -2486258314840144757630400 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host117).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host117 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged117_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host117 = -58313884797280133496960 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host117).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked118 : score (matrix 8 0x408713) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host118 = matrix 8 0x408713 :=
    padded_eq 0x408713 Erdos23Certificate103R1H8Core.padding118 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host118 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags118_4, Erdos23Certificate103R1H8Core.tagsOK118_4, Erdos23Certificate103R1H8Core.tagLabelsOK118_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host118 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags118_5, Erdos23Certificate103R1H8Core.tagsOK118_5, Erdos23Certificate103R1H8Core.tagLabelsOK118_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host118 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags118_6, Erdos23Certificate103R1H8Core.tagsOK118_6, Erdos23Certificate103R1H8Core.tagLabelsOK118_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host118 = -4792433696755200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host118).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host118 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged118_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host118 = -46205042688000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host118).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host118 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged118_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host118 = -105945367392000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host118).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host118 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged118_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host118 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host118).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host118 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged118_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host118 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host118).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host118 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged118_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host118 = 2138604071591124442348800 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host118).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host118 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged118_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host118 = 2166754156062522034118400 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host118).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host118 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged118_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host118 = 4667144057429223704083200 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host118).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host118 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged118_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host118 = 4969217064091566418300800 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host118).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host118 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged118_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host118 = -1184200114774534021497600 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host118).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host118 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged118_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host118 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host118).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host118 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged118_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host118 = 2976961687594847754393600 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host118).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host118 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged118_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host118 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host118).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host118 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged118_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host118 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host118).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host118 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged118_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host118 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host118).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host118 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged118_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host118 = -9876257333455065320808000 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host118).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host118 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged118_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host118 = -826339530362610086496000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host118).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host118 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged118_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host118 = 1502638250421952215257280 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host118).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host118 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged118_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host118 = 521240010999814462933440 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host118).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host118 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged118_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host118 = -2169316042821129370896000 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host118).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host118 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged118_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host118 = -58137830057487768262080 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host118).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked119 : score (matrix 8 0x1008713) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host119 = matrix 8 0x1008713 :=
    padded_eq 0x1008713 Erdos23Certificate103R1H8Core.padding119 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host119 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags119_4, Erdos23Certificate103R1H8Core.tagsOK119_4, Erdos23Certificate103R1H8Core.tagLabelsOK119_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host119 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags119_5, Erdos23Certificate103R1H8Core.tagsOK119_5, Erdos23Certificate103R1H8Core.tagLabelsOK119_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host119 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags119_6, Erdos23Certificate103R1H8Core.tagsOK119_6, Erdos23Certificate103R1H8Core.tagLabelsOK119_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host119 = -4020372443980800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host119).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host119 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged119_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host119 = -92410085376000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host119).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host119 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged119_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host119 = 1307689299552000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host119).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host119 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged119_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host119 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host119).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host119 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged119_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host119 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host119).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host119 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged119_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host119 = -679104682379799084230400 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host119).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host119 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged119_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host119 = 3102405914335377901680000 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host119).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host119 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged119_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host119 = 5816171511066804790032000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host119).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host119 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged119_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host119 = -5355273362561998124054400 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host119).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host119 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged119_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host119 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host119).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host119 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged119_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host119 = 3711603881745831973132800 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host119).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host119 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged119_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host119 = 4842241006602208850841600 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host119).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host119 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged119_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host119 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host119).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host119 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged119_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host119 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host119).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host119 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged119_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host119 = -900402819232047784332000 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host119).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host119 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged119_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host119 = -2563981320464987533200000 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host119).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host119 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged119_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host119 = -4710425429499956702899200 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host119).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host119 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged119_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host119 = -539341849379342236841280 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host119).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host119 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged119_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host119 = 158725593026466387301440 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host119).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host119 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged119_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host119 = -135728318066803309154880 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host119).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host119 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged119_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host119 = -58203104613044871724320 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host119).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checkedWindow105 (i : Fin 15) :
    score (matrix 8 (FlagHosts8.masks8[105 + i.val]?.getD 0)) < 0 := by
  fin_cases i
  · exact checked105
  · exact checked106
  · exact checked107
  · exact checked108
  · exact checked109
  · exact checked110
  · exact checked111
  · exact checked112
  · exact checked113
  · exact checked114
  · exact checked115
  · exact checked116
  · exact checked117
  · exact checked118
  · exact checked119
end Erdos23Certificate103R1H8
