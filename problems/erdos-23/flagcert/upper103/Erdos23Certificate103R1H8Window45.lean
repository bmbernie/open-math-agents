import Erdos23Certificate103R1H8CoreBridge
import Erdos23Certificate103R1H8CoreHost45
import Erdos23Certificate103R1H8CoreHost46
import Erdos23Certificate103R1H8CoreHost47
import Erdos23Certificate103R1H8CoreHost48
import Erdos23Certificate103R1H8CoreHost49
import Erdos23Certificate103R1H8CoreHost50
import Erdos23Certificate103R1H8CoreHost51
import Erdos23Certificate103R1H8CoreHost52
import Erdos23Certificate103R1H8CoreHost53
import Erdos23Certificate103R1H8CoreHost54
import Erdos23Certificate103R1H8CoreHost55
import Erdos23Certificate103R1H8CoreHost56
import Erdos23Certificate103R1H8CoreHost57
import Erdos23Certificate103R1H8CoreHost58
import Erdos23Certificate103R1H8CoreHost59

namespace Erdos23Certificate103R1H8
open Erdos23Enumeration
set_option maxHeartbeats 400000
set_option maxRecDepth 12000

theorem checked45 : score (matrix 8 0x401084b) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host45 = matrix 8 0x401084b :=
    padded_eq 0x401084b Erdos23Certificate103R1H8Core.padding45 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host45 = -8856520900300800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host45).trans Erdos23Certificate103R1H8Core.value45_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host45 = -6600720384000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host45).trans Erdos23Certificate103R1H8Core.value45_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host45 = -14534934336000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host45).trans Erdos23Certificate103R1H8Core.value45_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host45 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host45).trans Erdos23Certificate103R1H8Core.value45_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host45 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host45).trans Erdos23Certificate103R1H8Core.value45_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host45 = -3956286811313096775273600 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host45).trans Erdos23Certificate103R1H8Core.value45_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host45 = -1615485896528610618000000 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host45).trans Erdos23Certificate103R1H8Core.value45_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host45 = 200622898788649192080000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host45).trans Erdos23Certificate103R1H8Core.value45_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host45 = -11180304269500344190848000 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host45).trans Erdos23Certificate103R1H8Core.value45_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host45 = 11822077881295668453772800 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host45).trans Erdos23Certificate103R1H8Core.value45_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host45 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host45).trans Erdos23Certificate103R1H8Core.value45_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host45 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host45).trans Erdos23Certificate103R1H8Core.value45_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host45 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host45).trans Erdos23Certificate103R1H8Core.value45_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host45 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host45).trans Erdos23Certificate103R1H8Core.value45_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host45 = 7355710106546530627908000 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host45).trans Erdos23Certificate103R1H8Core.value45_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host45 = 6048791333038837373558400 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host45).trans Erdos23Certificate103R1H8Core.value45_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host45 = -916371511833087313344000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host45).trans Erdos23Certificate103R1H8Core.value45_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host45 = 546447616905289033405440 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host45).trans Erdos23Certificate103R1H8Core.value45_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host45 = 96790855157448696960480 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host45).trans Erdos23Certificate103R1H8Core.value45_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host45 = 417501029792389980852480 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host45).trans Erdos23Certificate103R1H8Core.value45_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host45 = -58163322671125538928000 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host45).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked46 : score (matrix 8 0x2084b) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host46 = matrix 8 0x2084b :=
    padded_eq 0x2084b Erdos23Certificate103R1H8Core.padding46 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host46 = -13756812871680000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host46).trans Erdos23Certificate103R1H8Core.value46_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host46 = 167218249728000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host46).trans Erdos23Certificate103R1H8Core.value46_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host46 = 771292638144000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host46).trans Erdos23Certificate103R1H8Core.value46_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host46 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host46).trans Erdos23Certificate103R1H8Core.value46_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host46 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host46).trans Erdos23Certificate103R1H8Core.value46_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host46 = 2393813115116495997657600 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host46).trans Erdos23Certificate103R1H8Core.value46_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host46 = -2377566752709807236448000 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host46).trans Erdos23Certificate103R1H8Core.value46_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host46 = 3978312021928818197337600 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host46).trans Erdos23Certificate103R1H8Core.value46_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host46 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host46).trans Erdos23Certificate103R1H8Core.value46_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host46 = 7298349458510956997203200 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host46).trans Erdos23Certificate103R1H8Core.value46_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host46 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host46).trans Erdos23Certificate103R1H8Core.value46_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host46 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host46).trans Erdos23Certificate103R1H8Core.value46_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host46 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host46).trans Erdos23Certificate103R1H8Core.value46_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host46 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host46).trans Erdos23Certificate103R1H8Core.value46_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host46 = -735197197548265978929600 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host46).trans Erdos23Certificate103R1H8Core.value46_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host46 = -473185875239401329043200 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host46).trans Erdos23Certificate103R1H8Core.value46_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host46 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host46).trans Erdos23Certificate103R1H8Core.value46_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host46 = -768474864109351078621440 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host46).trans Erdos23Certificate103R1H8Core.value46_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host46 = -314966228567142781800000 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host46).trans Erdos23Certificate103R1H8Core.value46_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host46 = 3759078126412223210490240 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host46).trans Erdos23Certificate103R1H8Core.value46_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host46 = -58140180013474002153600 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host46).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked47 : score (matrix 8 0x102084b) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host47 = matrix 8 0x102084b :=
    padded_eq 0x102084b Erdos23Certificate103R1H8Core.padding47 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host47 = -8255067143155200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host47).trans Erdos23Certificate103R1H8Core.value47_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host47 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host47).trans Erdos23Certificate103R1H8Core.value47_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host47 = 1246300388928000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host47).trans Erdos23Certificate103R1H8Core.value47_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host47 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host47).trans Erdos23Certificate103R1H8Core.value47_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host47 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host47).trans Erdos23Certificate103R1H8Core.value47_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host47 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host47).trans Erdos23Certificate103R1H8Core.value47_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host47 = -26764338931961885778355200 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host47).trans Erdos23Certificate103R1H8Core.value47_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host47 = -8735566699356534658828800 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host47).trans Erdos23Certificate103R1H8Core.value47_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host47 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host47).trans Erdos23Certificate103R1H8Core.value47_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host47 = 13861865774162126964441600 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host47).trans Erdos23Certificate103R1H8Core.value47_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host47 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host47).trans Erdos23Certificate103R1H8Core.value47_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host47 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host47).trans Erdos23Certificate103R1H8Core.value47_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host47 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host47).trans Erdos23Certificate103R1H8Core.value47_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host47 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host47).trans Erdos23Certificate103R1H8Core.value47_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host47 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host47).trans Erdos23Certificate103R1H8Core.value47_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host47 = 34974569610721623635683200 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host47).trans Erdos23Certificate103R1H8Core.value47_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host47 = -5876821529404234270099200 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host47).trans Erdos23Certificate103R1H8Core.value47_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host47 = -798667032302009533609920 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host47).trans Erdos23Certificate103R1H8Core.value47_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host47 = 216924919511042992521600 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host47).trans Erdos23Certificate103R1H8Core.value47_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host47 = 72646548254185184337600 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host47).trans Erdos23Certificate103R1H8Core.value47_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host47 = -58154094602885463909120 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host47).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked48 : score (matrix 8 0x402084b) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host48 = matrix 8 0x402084b :=
    padded_eq 0x402084b Erdos23Certificate103R1H8Core.padding48 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host48 = -9090167022259200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host48).trans Erdos23Certificate103R1H8Core.value48_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host48 = 369640341504000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host48).trans Erdos23Certificate103R1H8Core.value48_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host48 = 1008566570976000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host48).trans Erdos23Certificate103R1H8Core.value48_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host48 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host48).trans Erdos23Certificate103R1H8Core.value48_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host48 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host48).trans Erdos23Certificate103R1H8Core.value48_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host48 = 3432171516301370777136000 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host48).trans Erdos23Certificate103R1H8Core.value48_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host48 = -2268251431899879063254400 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host48).trans Erdos23Certificate103R1H8Core.value48_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host48 = -327052334942151350025600 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host48).trans Erdos23Certificate103R1H8Core.value48_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host48 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host48).trans Erdos23Certificate103R1H8Core.value48_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host48 = 8056753428222293763859200 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host48).trans Erdos23Certificate103R1H8Core.value48_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host48 = 8393822736079047616051200 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host48).trans Erdos23Certificate103R1H8Core.value48_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host48 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host48).trans Erdos23Certificate103R1H8Core.value48_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host48 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host48).trans Erdos23Certificate103R1H8Core.value48_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host48 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host48).trans Erdos23Certificate103R1H8Core.value48_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host48 = -776481051403036209976800 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host48).trans Erdos23Certificate103R1H8Core.value48_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host48 = -7174422165940749389952000 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host48).trans Erdos23Certificate103R1H8Core.value48_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host48 = -2513722355876803623609600 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host48).trans Erdos23Certificate103R1H8Core.value48_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host48 = -776240656235983212035520 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host48).trans Erdos23Certificate103R1H8Core.value48_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host48 = 1240698615517941329832480 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host48).trans Erdos23Certificate103R1H8Core.value48_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host48 = 366500723389364682806400 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host48).trans Erdos23Certificate103R1H8Core.value48_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host48 = -58183086567784679168640 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host48).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked49 : score (matrix 8 0x10084b) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host49 = matrix 8 0x10084b :=
    padded_eq 0x10084b Erdos23Certificate103R1H8Core.padding49 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host49 = -14128849841932800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host49).trans Erdos23Certificate103R1H8Core.value49_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host49 = 292631937024000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host49).trans Erdos23Certificate103R1H8Core.value49_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host49 = 925580110464000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host49).trans Erdos23Certificate103R1H8Core.value49_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host49 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host49).trans Erdos23Certificate103R1H8Core.value49_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host49 = -1056281956800000000000000 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host49).trans Erdos23Certificate103R1H8Core.value49_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host49 = 806283123238989793353600 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host49).trans Erdos23Certificate103R1H8Core.value49_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host49 = 8352129498940140510268800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host49).trans Erdos23Certificate103R1H8Core.value49_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host49 = 8122559242281316546608000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host49).trans Erdos23Certificate103R1H8Core.value49_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host49 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host49).trans Erdos23Certificate103R1H8Core.value49_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host49 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host49).trans Erdos23Certificate103R1H8Core.value49_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host49 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host49).trans Erdos23Certificate103R1H8Core.value49_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host49 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host49).trans Erdos23Certificate103R1H8Core.value49_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host49 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host49).trans Erdos23Certificate103R1H8Core.value49_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host49 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host49).trans Erdos23Certificate103R1H8Core.value49_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host49 = -2403419582782609517872800 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host49).trans Erdos23Certificate103R1H8Core.value49_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host49 = -4328606574673162626441600 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host49).trans Erdos23Certificate103R1H8Core.value49_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host49 = -2430722673977480347564800 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host49).trans Erdos23Certificate103R1H8Core.value49_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host49 = -361897886722795215769920 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host49).trans Erdos23Certificate103R1H8Core.value49_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host49 = 3433256316265772550970080 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host49).trans Erdos23Certificate103R1H8Core.value49_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host49 = 2719235244418440190837440 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host49).trans Erdos23Certificate103R1H8Core.value49_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host49 = -58103044256188115611200 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host49).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked50 : score (matrix 8 0x410084b) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host50 = matrix 8 0x410084b :=
    padded_eq 0x410084b Erdos23Certificate103R1H8Core.padding50 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host50 = -8556502688409600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host50).trans Erdos23Certificate103R1H8Core.value50_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host50 = -387242262528000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host50).trans Erdos23Certificate103R1H8Core.value50_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host50 = 2910015351072000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host50).trans Erdos23Certificate103R1H8Core.value50_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host50 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host50).trans Erdos23Certificate103R1H8Core.value50_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host50 = -1416395259936000000000000 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host50).trans Erdos23Certificate103R1H8Core.value50_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host50 = -10548379997738768892528000 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host50).trans Erdos23Certificate103R1H8Core.value50_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host50 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host50).trans Erdos23Certificate103R1H8Core.value50_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host50 = 574337208207625003008000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host50).trans Erdos23Certificate103R1H8Core.value50_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host50 = 3819873745982981213136000 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host50).trans Erdos23Certificate103R1H8Core.value50_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host50 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host50).trans Erdos23Certificate103R1H8Core.value50_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host50 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host50).trans Erdos23Certificate103R1H8Core.value50_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host50 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host50).trans Erdos23Certificate103R1H8Core.value50_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host50 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host50).trans Erdos23Certificate103R1H8Core.value50_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host50 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host50).trans Erdos23Certificate103R1H8Core.value50_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host50 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host50).trans Erdos23Certificate103R1H8Core.value50_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host50 = -714973445384368558291200 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host50).trans Erdos23Certificate103R1H8Core.value50_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host50 = 5632796362822675306905600 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host50).trans Erdos23Certificate103R1H8Core.value50_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host50 = -47865038622688549516800 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host50).trans Erdos23Certificate103R1H8Core.value50_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host50 = 3416138482668009836256000 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host50).trans Erdos23Certificate103R1H8Core.value50_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host50 = 5260085506811176453501440 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host50).trans Erdos23Certificate103R1H8Core.value50_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host50 = -58112035054958187528960 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host50).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked51 : score (matrix 8 0x810084b) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host51 = matrix 8 0x810084b :=
    padded_eq 0x810084b Erdos23Certificate103R1H8Core.padding51 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host51 = -7301243751206400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host51).trans Erdos23Certificate103R1H8Core.value51_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host51 = 367440101376000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host51).trans Erdos23Certificate103R1H8Core.value51_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host51 = 3153638367072000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host51).trans Erdos23Certificate103R1H8Core.value51_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host51 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host51).trans Erdos23Certificate103R1H8Core.value51_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host51 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host51).trans Erdos23Certificate103R1H8Core.value51_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host51 = -2230249741030696955875200 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host51).trans Erdos23Certificate103R1H8Core.value51_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host51 = -2553256773647997998083200 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host51).trans Erdos23Certificate103R1H8Core.value51_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host51 = 6287440508576487778032000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host51).trans Erdos23Certificate103R1H8Core.value51_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host51 = -11026126386574523853465600 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host51).trans Erdos23Certificate103R1H8Core.value51_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host51 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host51).trans Erdos23Certificate103R1H8Core.value51_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host51 = 16242107034528325532505600 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host51).trans Erdos23Certificate103R1H8Core.value51_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host51 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host51).trans Erdos23Certificate103R1H8Core.value51_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host51 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host51).trans Erdos23Certificate103R1H8Core.value51_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host51 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host51).trans Erdos23Certificate103R1H8Core.value51_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host51 = -9890646984048057278522400 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host51).trans Erdos23Certificate103R1H8Core.value51_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host51 = -2503940112180344502864000 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host51).trans Erdos23Certificate103R1H8Core.value51_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host51 = -4367377130178858313651200 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host51).trans Erdos23Certificate103R1H8Core.value51_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host51 = -772299169408781255073600 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host51).trans Erdos23Certificate103R1H8Core.value51_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host51 = 720518650178941250815680 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host51).trans Erdos23Certificate103R1H8Core.value51_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host51 = -10765360037494603776000 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host51).trans Erdos23Certificate103R1H8Core.value51_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host51 = -13884760746581400199957920 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host51).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked52 : score (matrix 8 0x8b) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host52 = matrix 8 0x8b :=
    padded_eq 0x8b Erdos23Certificate103R1H8Core.padding52 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host52 = -30427423970112000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host52).trans Erdos23Certificate103R1H8Core.value52_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host52 = 1931810832384000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host52).trans Erdos23Certificate103R1H8Core.value52_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host52 = 0 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host52).trans Erdos23Certificate103R1H8Core.value52_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host52 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host52).trans Erdos23Certificate103R1H8Core.value52_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host52 = 1661557487520000000000000 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host52).trans Erdos23Certificate103R1H8Core.value52_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host52 = -3046519926971536078656000 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host52).trans Erdos23Certificate103R1H8Core.value52_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host52 = 21464715947542855920806400 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host52).trans Erdos23Certificate103R1H8Core.value52_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host52 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host52).trans Erdos23Certificate103R1H8Core.value52_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host52 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host52).trans Erdos23Certificate103R1H8Core.value52_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host52 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host52).trans Erdos23Certificate103R1H8Core.value52_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host52 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host52).trans Erdos23Certificate103R1H8Core.value52_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host52 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host52).trans Erdos23Certificate103R1H8Core.value52_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host52 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host52).trans Erdos23Certificate103R1H8Core.value52_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host52 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host52).trans Erdos23Certificate103R1H8Core.value52_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host52 = -495730740083321332771200 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host52).trans Erdos23Certificate103R1H8Core.value52_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host52 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host52).trans Erdos23Certificate103R1H8Core.value52_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host52 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host52).trans Erdos23Certificate103R1H8Core.value52_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host52 = 126404167184334028751040 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host52).trans Erdos23Certificate103R1H8Core.value52_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host52 = 880287892790135915188800 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host52).trans Erdos23Certificate103R1H8Core.value52_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host52 = 7846680638110671720115200 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host52).trans Erdos23Certificate103R1H8Core.value52_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host52 = -58217671634859826565760 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host52).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked53 : score (matrix 8 0x88b) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host53 = matrix 8 0x88b :=
    padded_eq 0x88b Erdos23Certificate103R1H8Core.padding53 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host53 = -24420006002534400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host53).trans Erdos23Certificate103R1H8Core.value53_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host53 = -61606723584000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host53).trans Erdos23Certificate103R1H8Core.value53_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host53 = 0 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host53).trans Erdos23Certificate103R1H8Core.value53_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host53 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host53).trans Erdos23Certificate103R1H8Core.value53_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host53 = 2342132396736000000000000 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host53).trans Erdos23Certificate103R1H8Core.value53_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host53 = 4620927159003751244505600 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host53).trans Erdos23Certificate103R1H8Core.value53_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host53 = 2759986813197168872985600 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host53).trans Erdos23Certificate103R1H8Core.value53_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host53 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host53).trans Erdos23Certificate103R1H8Core.value53_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host53 = -476020057490293645728000 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host53).trans Erdos23Certificate103R1H8Core.value53_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host53 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host53).trans Erdos23Certificate103R1H8Core.value53_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host53 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host53).trans Erdos23Certificate103R1H8Core.value53_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host53 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host53).trans Erdos23Certificate103R1H8Core.value53_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host53 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host53).trans Erdos23Certificate103R1H8Core.value53_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host53 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host53).trans Erdos23Certificate103R1H8Core.value53_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host53 = 7442406271053597750182400 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host53).trans Erdos23Certificate103R1H8Core.value53_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host53 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host53).trans Erdos23Certificate103R1H8Core.value53_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host53 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host53).trans Erdos23Certificate103R1H8Core.value53_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host53 = 141434391078112120942080 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host53).trans Erdos23Certificate103R1H8Core.value53_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host53 = 722351268894208550918400 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host53).trans Erdos23Certificate103R1H8Core.value53_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host53 = 6870134350876959432192000 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host53).trans Erdos23Certificate103R1H8Core.value53_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host53 = -58260132768895674001920 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host53).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked54 : score (matrix 8 0x2088b) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host54 = matrix 8 0x2088b :=
    padded_eq 0x2088b Erdos23Certificate103R1H8Core.padding54 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host54 = -18038284021670400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host54).trans Erdos23Certificate103R1H8Core.value54_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host54 = 125413687296000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host54).trans Erdos23Certificate103R1H8Core.value54_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host54 = -300610094784000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host54).trans Erdos23Certificate103R1H8Core.value54_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host54 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host54).trans Erdos23Certificate103R1H8Core.value54_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host54 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host54).trans Erdos23Certificate103R1H8Core.value54_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host54 = 2152159911083504211772800 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host54).trans Erdos23Certificate103R1H8Core.value54_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host54 = 11236299633953944485350400 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host54).trans Erdos23Certificate103R1H8Core.value54_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host54 = -531251862087899876544000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host54).trans Erdos23Certificate103R1H8Core.value54_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host54 = -1953765388480736584742400 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host54).trans Erdos23Certificate103R1H8Core.value54_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host54 = 1795341584017775571033600 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host54).trans Erdos23Certificate103R1H8Core.value54_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host54 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host54).trans Erdos23Certificate103R1H8Core.value54_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host54 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host54).trans Erdos23Certificate103R1H8Core.value54_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host54 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host54).trans Erdos23Certificate103R1H8Core.value54_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host54 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host54).trans Erdos23Certificate103R1H8Core.value54_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host54 = 6480444463235699460964800 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host54).trans Erdos23Certificate103R1H8Core.value54_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host54 = -5643493346519447927760000 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host54).trans Erdos23Certificate103R1H8Core.value54_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host54 = -100609883234846674502400 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host54).trans Erdos23Certificate103R1H8Core.value54_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host54 = 591737201093974888305600 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host54).trans Erdos23Certificate103R1H8Core.value54_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host54 = -471436181457701272404480 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host54).trans Erdos23Certificate103R1H8Core.value54_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host54 = 4599797243747301785806080 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host54).trans Erdos23Certificate103R1H8Core.value54_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host54 = -58257053806831932720000 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host54).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked55 : score (matrix 8 0x82088b) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host55 = matrix 8 0x82088b :=
    padded_eq 0x82088b Erdos23Certificate103R1H8Core.padding55 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host55 = -11586419322624000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host55).trans Erdos23Certificate103R1H8Core.value55_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host55 = -4400480256000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host55).trans Erdos23Certificate103R1H8Core.value55_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host55 = -284611845504000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host55).trans Erdos23Certificate103R1H8Core.value55_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host55 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host55).trans Erdos23Certificate103R1H8Core.value55_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host55 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host55).trans Erdos23Certificate103R1H8Core.value55_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host55 = 4174654409024318071296000 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host55).trans Erdos23Certificate103R1H8Core.value55_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host55 = -31269972300257188455436800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host55).trans Erdos23Certificate103R1H8Core.value55_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host55 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host55).trans Erdos23Certificate103R1H8Core.value55_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host55 = 29630620992670075426406400 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host55).trans Erdos23Certificate103R1H8Core.value55_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host55 = 2514518140619355765811200 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host55).trans Erdos23Certificate103R1H8Core.value55_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host55 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host55).trans Erdos23Certificate103R1H8Core.value55_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host55 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host55).trans Erdos23Certificate103R1H8Core.value55_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host55 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host55).trans Erdos23Certificate103R1H8Core.value55_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host55 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host55).trans Erdos23Certificate103R1H8Core.value55_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host55 = 3169023148251588082790400 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host55).trans Erdos23Certificate103R1H8Core.value55_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host55 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host55).trans Erdos23Certificate103R1H8Core.value55_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host55 = 205151550730691570611200 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host55).trans Erdos23Certificate103R1H8Core.value55_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host55 = 1287531235644717285957120 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host55).trans Erdos23Certificate103R1H8Core.value55_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host55 = -542168803146940404456960 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host55).trans Erdos23Certificate103R1H8Core.value55_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host55 = 2647781989549241659392000 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host55).trans Erdos23Certificate103R1H8Core.value55_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host55 = -58291285298140997629440 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host55).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked56 : score (matrix 8 0x102088b) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host56 = matrix 8 0x102088b :=
    padded_eq 0x102088b Erdos23Certificate103R1H8Core.padding56 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host56 = -14544094665369600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host56).trans Erdos23Certificate103R1H8Core.value56_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host56 = 371840581632000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host56).trans Erdos23Certificate103R1H8Core.value56_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host56 = -1045022603616000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host56).trans Erdos23Certificate103R1H8Core.value56_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host56 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host56).trans Erdos23Certificate103R1H8Core.value56_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host56 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host56).trans Erdos23Certificate103R1H8Core.value56_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host56 = -477285639137463352819200 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host56).trans Erdos23Certificate103R1H8Core.value56_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host56 = -25080783186527839180800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host56).trans Erdos23Certificate103R1H8Core.value56_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host56 = 6566077610650083227673600 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host56).trans Erdos23Certificate103R1H8Core.value56_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host56 = -1188194818729634094124800 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host56).trans Erdos23Certificate103R1H8Core.value56_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host56 = 2060009840519433424166400 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host56).trans Erdos23Certificate103R1H8Core.value56_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host56 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host56).trans Erdos23Certificate103R1H8Core.value56_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host56 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host56).trans Erdos23Certificate103R1H8Core.value56_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host56 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host56).trans Erdos23Certificate103R1H8Core.value56_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host56 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host56).trans Erdos23Certificate103R1H8Core.value56_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host56 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host56).trans Erdos23Certificate103R1H8Core.value56_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host56 = 2010779898834269868120000 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host56).trans Erdos23Certificate103R1H8Core.value56_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host56 = 3444056285730835040294400 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host56).trans Erdos23Certificate103R1H8Core.value56_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host56 = 1321578930346186978344960 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host56).trans Erdos23Certificate103R1H8Core.value56_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host56 = 836732922395304410317440 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host56).trans Erdos23Certificate103R1H8Core.value56_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host56 = 610302587064674941509120 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host56).trans Erdos23Certificate103R1H8Core.value56_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host56 = -58299852866437395698880 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host56).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked57 : score (matrix 8 0x202088b) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host57 = matrix 8 0x202088b :=
    padded_eq 0x202088b Erdos23Certificate103R1H8Core.padding57 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host57 = -11920071515212800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host57).trans Erdos23Certificate103R1H8Core.value57_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host57 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host57).trans Erdos23Certificate103R1H8Core.value57_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host57 = 126686810112000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host57).trans Erdos23Certificate103R1H8Core.value57_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host57 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host57).trans Erdos23Certificate103R1H8Core.value57_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host57 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host57).trans Erdos23Certificate103R1H8Core.value57_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host57 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host57).trans Erdos23Certificate103R1H8Core.value57_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host57 = -27760163157088147925740800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host57).trans Erdos23Certificate103R1H8Core.value57_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host57 = 6273016450516145076595200 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host57).trans Erdos23Certificate103R1H8Core.value57_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host57 = -2978913055986820722067200 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host57).trans Erdos23Certificate103R1H8Core.value57_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host57 = 34204101962231359889913600 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host57).trans Erdos23Certificate103R1H8Core.value57_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host57 = -5735811751578239528448000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host57).trans Erdos23Certificate103R1H8Core.value57_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host57 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host57).trans Erdos23Certificate103R1H8Core.value57_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host57 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host57).trans Erdos23Certificate103R1H8Core.value57_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host57 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host57).trans Erdos23Certificate103R1H8Core.value57_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host57 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host57).trans Erdos23Certificate103R1H8Core.value57_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host57 = 6493507518959303054112000 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host57).trans Erdos23Certificate103R1H8Core.value57_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host57 = -1095584119512614389555200 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host57).trans Erdos23Certificate103R1H8Core.value57_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host57 = 1093513486085593215619200 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host57).trans Erdos23Certificate103R1H8Core.value57_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host57 = 71357913934343088618240 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host57).trans Erdos23Certificate103R1H8Core.value57_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host57 = 1170178734453397433685120 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host57).trans Erdos23Certificate103R1H8Core.value57_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host57 = -58180723086480807267840 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host57).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked58 : score (matrix 8 0x802088b) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host58 = matrix 8 0x802088b :=
    padded_eq 0x802088b Erdos23Certificate103R1H8Core.padding58 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host58 = -12855177464947200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host58).trans Erdos23Certificate103R1H8Core.value58_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host58 = -2200240128000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host58).trans Erdos23Certificate103R1H8Core.value58_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host58 = 716872667904000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host58).trans Erdos23Certificate103R1H8Core.value58_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host58 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host58).trans Erdos23Certificate103R1H8Core.value58_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host58 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host58).trans Erdos23Certificate103R1H8Core.value58_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host58 = 1243654032939061856659200 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host58).trans Erdos23Certificate103R1H8Core.value58_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host58 = -6626785288904157167654400 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host58).trans Erdos23Certificate103R1H8Core.value58_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host58 = 5563959267583101537100800 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host58).trans Erdos23Certificate103R1H8Core.value58_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host58 = 15865476803151521567299200 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host58).trans Erdos23Certificate103R1H8Core.value58_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host58 = 229529155918818027801600 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host58).trans Erdos23Certificate103R1H8Core.value58_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host58 = -3340406895324593147251200 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host58).trans Erdos23Certificate103R1H8Core.value58_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host58 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host58).trans Erdos23Certificate103R1H8Core.value58_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host58 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host58).trans Erdos23Certificate103R1H8Core.value58_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host58 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host58).trans Erdos23Certificate103R1H8Core.value58_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host58 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host58).trans Erdos23Certificate103R1H8Core.value58_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host58 = -4524685559493730911316800 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host58).trans Erdos23Certificate103R1H8Core.value58_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host58 = 2806541482323353075596800 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host58).trans Erdos23Certificate103R1H8Core.value58_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host58 = 926201146033390999958400 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host58).trans Erdos23Certificate103R1H8Core.value58_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host58 = -285094118913069433505760 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host58).trans Erdos23Certificate103R1H8Core.value58_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host58 = 223801694376533272091520 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host58).trans Erdos23Certificate103R1H8Core.value58_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host58 = -58313317480970323220640 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host58).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked59 : score (matrix 8 0x108b) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host59 = matrix 8 0x108b :=
    padded_eq 0x108b Erdos23Certificate103R1H8Core.padding59 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host59 = -25598114154547200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host59).trans Erdos23Certificate103R1H8Core.value59_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host59 = 803087646720000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host59).trans Erdos23Certificate103R1H8Core.value59_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host59 = -291962001888000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host59).trans Erdos23Certificate103R1H8Core.value59_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host59 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host59).trans Erdos23Certificate103R1H8Core.value59_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host59 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host59).trans Erdos23Certificate103R1H8Core.value59_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host59 = -526643838263468102150400 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host59).trans Erdos23Certificate103R1H8Core.value59_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host59 = -11482219935070982508211200 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host59).trans Erdos23Certificate103R1H8Core.value59_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host59 = 3484609160330457263116800 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host59).trans Erdos23Certificate103R1H8Core.value59_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host59 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host59).trans Erdos23Certificate103R1H8Core.value59_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host59 = 6106702927481968813056000 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host59).trans Erdos23Certificate103R1H8Core.value59_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host59 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host59).trans Erdos23Certificate103R1H8Core.value59_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host59 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host59).trans Erdos23Certificate103R1H8Core.value59_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host59 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host59).trans Erdos23Certificate103R1H8Core.value59_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host59 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host59).trans Erdos23Certificate103R1H8Core.value59_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host59 = -1861612777087464637948800 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host59).trans Erdos23Certificate103R1H8Core.value59_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host59 = 23572147883643087620126400 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host59).trans Erdos23Certificate103R1H8Core.value59_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host59 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host59).trans Erdos23Certificate103R1H8Core.value59_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host59 = -145493113965375076064640 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host59).trans Erdos23Certificate103R1H8Core.value59_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host59 = -644374360066145999356800 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host59).trans Erdos23Certificate103R1H8Core.value59_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host59 = 6525667857797829928051200 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host59).trans Erdos23Certificate103R1H8Core.value59_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host59 = -58204704915292699381440 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host59).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checkedWindow45 (i : Fin 15) :
    score (matrix 8 (FlagHosts8.masks8[45 + i.val]?.getD 0)) < 0 := by
  fin_cases i
  · exact checked45
  · exact checked46
  · exact checked47
  · exact checked48
  · exact checked49
  · exact checked50
  · exact checked51
  · exact checked52
  · exact checked53
  · exact checked54
  · exact checked55
  · exact checked56
  · exact checked57
  · exact checked58
  · exact checked59
end Erdos23Certificate103R1H8
