import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreHost065Pairs
import Erdos23Certificate90H8CoreHost065Grams
import Erdos23Certificate90H8WideWindow060
import Erdos23Certificate90H8CoreHost066Pairs
import Erdos23Certificate90H8CoreHost066Grams
import Erdos23Certificate90H8CoreHost067Pairs
import Erdos23Certificate90H8CoreHost067Grams
import Erdos23Certificate90H8CoreHost068Pairs
import Erdos23Certificate90H8CoreHost068Grams
import Erdos23Certificate90H8CoreHost069Pairs
import Erdos23Certificate90H8CoreHost069Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked65 : score (matrix 8 0x808108b) < 0 := by
  have padded : Erdos23Certificate90H8Core.host65 = matrix 8 0x808108b :=
    Erdos23Certificate90H8.padded_eq 0x808108b Erdos23Certificate90H8Core.padding65 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host65 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host65 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags65_2, Erdos23Certificate90H8Core.tagOK65_2, Erdos23Certificate90H8Core.tagLabel65_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host65 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags65_3, Erdos23Certificate90H8Core.tagOK65_3, Erdos23Certificate90H8Core.tagLabel65_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host65 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags65_4, Erdos23Certificate90H8Core.tagOK65_4, Erdos23Certificate90H8Core.tagLabel65_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host65 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags65_5, Erdos23Certificate90H8Core.tagOK65_5, Erdos23Certificate90H8Core.tagLabel65_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host65 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags65_6, Erdos23Certificate90H8Core.tagOK65_6, Erdos23Certificate90H8Core.tagLabel65_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host65 = 272399105673074166183936000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host65 tags4 tags5).trans Erdos23Certificate90H8Core.number65_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host65 = 0 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host65 tags5).trans Erdos23Certificate90H8Core.number65_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host65 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host65 tags6).trans Erdos23Certificate90H8Core.number65_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host65 = -1977446409650806823484501770906112000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host65 tags6).trans Erdos23Certificate90H8Core.number65_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host65 = 1189868536749036688130138853514752000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host65 tags6).trans Erdos23Certificate90H8Core.number65_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host65 = -148939914983723396628480000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host65 tags6).trans Erdos23Certificate90H8Core.number65_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host65 = 509913205102466051927040000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host65 tags6).trans Erdos23Certificate90H8Core.number65_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host65 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host65 tags6).trans Erdos23Certificate90H8Core.number65_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host65 = -4033470844260704971813772869632000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host65 tags6).trans Erdos23Certificate90H8Core.number65_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host65 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host65 Erdos23Certificate90H8Core.tags65_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host65 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number65_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host65 = 285634031641699972111024576814807040 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host65 Erdos23Certificate90H8Core.tags65_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host65 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number65_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host65 = -17596218076360791513278514403737600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host65 Erdos23Certificate90H8Core.tags65_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host65 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number65_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host65 = 234346529938500903084886599014891520 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host65 Erdos23Certificate90H8Core.tags65_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host65 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number65_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host65 = 53992567319268501577288854632878080 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host65 Erdos23Certificate90H8Core.tags65_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host65 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number65_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host65 = 18162853241369431729327018082611200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host65 Erdos23Certificate90H8Core.tags65_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host65 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number65_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host65 = -132488295347648537889604691430850560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host65 Erdos23Certificate90H8Core.tags65_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host65 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number65_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host65 = 101642201692684362642488797930106880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host65 Erdos23Certificate90H8Core.tags65_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host65 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number65_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host65 = 108556087603284012947655418057374720 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host65 Erdos23Certificate90H8Core.tags65_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host65 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number65_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host65 = -88756262907678436103047216806912000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host65 Erdos23Certificate90H8Core.tags65_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host65 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number65_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host65 = 18675221543672310380045951985254400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host65 Erdos23Certificate90H8Core.tags65_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host65 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number65_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host65 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host65 = -424193149313433313665047582122598400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost65
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host65 = -263380618855603541941478507166720 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host65).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked66 : score (matrix 8 0x408b) < 0 := by
  have padded : Erdos23Certificate90H8Core.host66 = matrix 8 0x408b :=
    Erdos23Certificate90H8.padded_eq 0x408b Erdos23Certificate90H8Core.padding66 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host66 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host66 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags66_2, Erdos23Certificate90H8Core.tagOK66_2, Erdos23Certificate90H8Core.tagLabel66_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host66 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags66_3, Erdos23Certificate90H8Core.tagOK66_3, Erdos23Certificate90H8Core.tagLabel66_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host66 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags66_4, Erdos23Certificate90H8Core.tagOK66_4, Erdos23Certificate90H8Core.tagLabel66_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host66 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags66_5, Erdos23Certificate90H8Core.tagOK66_5, Erdos23Certificate90H8Core.tagLabel66_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host66 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags66_6, Erdos23Certificate90H8Core.tagOK66_6, Erdos23Certificate90H8Core.tagLabel66_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host66 = -485539878927254748613632000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host66 tags4 tags5).trans Erdos23Certificate90H8Core.number66_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host66 = 73382032769682954240000000000000000 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host66 tags5).trans Erdos23Certificate90H8Core.number66_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host66 = -871240955861945274439680000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host66 tags6).trans Erdos23Certificate90H8Core.number66_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host66 = -819811785711507847695360000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host66 tags6).trans Erdos23Certificate90H8Core.number66_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host66 = 1548652262058922399948800000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host66 tags6).trans Erdos23Certificate90H8Core.number66_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host66 = -191816557176007404748800000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host66 tags6).trans Erdos23Certificate90H8Core.number66_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host66 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host66 tags6).trans Erdos23Certificate90H8Core.number66_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host66 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host66 tags6).trans Erdos23Certificate90H8Core.number66_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host66 = 680081387527894877521920000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host66 tags6).trans Erdos23Certificate90H8Core.number66_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host66 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host66 Erdos23Certificate90H8Core.tags66_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host66 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number66_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host66 = 220238304765727264170207888700293120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host66 Erdos23Certificate90H8Core.tags66_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host66 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number66_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host66 = 28501436568582284972794039443456000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host66 Erdos23Certificate90H8Core.tags66_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host66 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number66_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host66 = -483983256273718648303172657165045760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host66 Erdos23Certificate90H8Core.tags66_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host66 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number66_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host66 = 38735165741819978185865249416273920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host66 Erdos23Certificate90H8Core.tags66_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host66 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number66_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host66 = -11306152127412115769680167915878400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host66 Erdos23Certificate90H8Core.tags66_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host66 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number66_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host66 = 1510045855964152762284647767668879360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host66 Erdos23Certificate90H8Core.tags66_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host66 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number66_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host66 = 204090257209505821804669543885025280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host66 Erdos23Certificate90H8Core.tags66_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host66 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number66_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host66 = 211233143603866220347426454044154880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host66 Erdos23Certificate90H8Core.tags66_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host66 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number66_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host66 = 114475360150140376716127551587788800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host66 Erdos23Certificate90H8Core.tags66_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host66 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number66_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host66 = 134347735811679253097926849029734400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host66 Erdos23Certificate90H8Core.tags66_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host66 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number66_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host66 = -2907000643165605370137600000000000000 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host66 = 1006652978663538268538994303749779200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost66
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host66 = -263308407938947878545177555539200 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host66).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked67 : score (matrix 8 0x8408b) < 0 := by
  have padded : Erdos23Certificate90H8Core.host67 = matrix 8 0x8408b :=
    Erdos23Certificate90H8.padded_eq 0x8408b Erdos23Certificate90H8Core.padding67 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host67 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host67 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags67_2, Erdos23Certificate90H8Core.tagOK67_2, Erdos23Certificate90H8Core.tagLabel67_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host67 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags67_3, Erdos23Certificate90H8Core.tagOK67_3, Erdos23Certificate90H8Core.tagLabel67_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host67 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags67_4, Erdos23Certificate90H8Core.tagOK67_4, Erdos23Certificate90H8Core.tagLabel67_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host67 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags67_5, Erdos23Certificate90H8Core.tagOK67_5, Erdos23Certificate90H8Core.tagLabel67_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host67 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags67_6, Erdos23Certificate90H8Core.tagOK67_6, Erdos23Certificate90H8Core.tagLabel67_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host67 = 336325175273280513374208000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host67 tags4 tags5).trans Erdos23Certificate90H8Core.number67_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host67 = -51799081955070320640000000000000000 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host67 tags5).trans Erdos23Certificate90H8Core.number67_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host67 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host67 tags6).trans Erdos23Certificate90H8Core.number67_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host67 = -1006595589595376174929920000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host67 tags6).trans Erdos23Certificate90H8Core.number67_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host67 = 1224624141617462778126851259678720000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host67 tags6).trans Erdos23Certificate90H8Core.number67_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host67 = -681512944319461602754560000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host67 tags6).trans Erdos23Certificate90H8Core.number67_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host67 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host67 tags6).trans Erdos23Certificate90H8Core.number67_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host67 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host67 tags6).trans Erdos23Certificate90H8Core.number67_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host67 = -687378642833562782699520000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host67 tags6).trans Erdos23Certificate90H8Core.number67_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host67 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host67 Erdos23Certificate90H8Core.tags67_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host67 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number67_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host67 = 399437438807199734873476112479887360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host67 Erdos23Certificate90H8Core.tags67_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host67 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number67_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host67 = 94564409994721918862800507138867200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host67 Erdos23Certificate90H8Core.tags67_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host67 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number67_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host67 = -823227233532779309186726261371699200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host67 Erdos23Certificate90H8Core.tags67_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host67 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number67_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host67 = -75460363526986089054590745794396160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host67 Erdos23Certificate90H8Core.tags67_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host67 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number67_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host67 = 6652131418656985047154550067916800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host67 Erdos23Certificate90H8Core.tags67_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host67 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number67_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host67 = 1969101682743036363559711990681559040 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host67 Erdos23Certificate90H8Core.tags67_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host67 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number67_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host67 = 1525063529651869180768936841498050560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host67 Erdos23Certificate90H8Core.tags67_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host67 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number67_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host67 = 111115803011222903402536016483450880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host67 Erdos23Certificate90H8Core.tags67_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host67 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number67_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host67 = -59609295343372093398202232832307200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host67 Erdos23Certificate90H8Core.tags67_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host67 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number67_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host67 = 190831289898233369429088052661452800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host67 Erdos23Certificate90H8Core.tags67_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host67 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number67_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host67 = -2938357669058453047633920000000000000 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host67 = 465961862033463553326337834296000000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost67
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host67 = -263355715914119526338075012497920 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host67).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked68 : score (matrix 8 0x10408b) < 0 := by
  have padded : Erdos23Certificate90H8Core.host68 = matrix 8 0x10408b :=
    Erdos23Certificate90H8.padded_eq 0x10408b Erdos23Certificate90H8Core.padding68 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host68 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host68 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags68_2, Erdos23Certificate90H8Core.tagOK68_2, Erdos23Certificate90H8Core.tagLabel68_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host68 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags68_3, Erdos23Certificate90H8Core.tagOK68_3, Erdos23Certificate90H8Core.tagLabel68_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host68 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags68_4, Erdos23Certificate90H8Core.tagOK68_4, Erdos23Certificate90H8Core.tagLabel68_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host68 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags68_5, Erdos23Certificate90H8Core.tagOK68_5, Erdos23Certificate90H8Core.tagLabel68_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host68 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags68_6, Erdos23Certificate90H8Core.tagOK68_6, Erdos23Certificate90H8Core.tagLabel68_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host68 = 494536605237686133771264000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host68 tags4 tags5).trans Erdos23Certificate90H8Core.number68_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host68 = 47482491792147793920000000000000000 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host68 tags5).trans Erdos23Certificate90H8Core.number68_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host68 = -3137138414457426029629440000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host68 tags6).trans Erdos23Certificate90H8Core.number68_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host68 = 1807581129532452936543294551609856000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host68 tags6).trans Erdos23Certificate90H8Core.number68_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host68 = 1021051258751079145628485533047808000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host68 tags6).trans Erdos23Certificate90H8Core.number68_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host68 = -170378236079865400688640000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host68 tags6).trans Erdos23Certificate90H8Core.number68_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host68 = 274570040233910302801920000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host68 tags6).trans Erdos23Certificate90H8Core.number68_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host68 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host68 tags6).trans Erdos23Certificate90H8Core.number68_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host68 = -366706712019342317736960000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host68 tags6).trans Erdos23Certificate90H8Core.number68_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host68 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host68 Erdos23Certificate90H8Core.tags68_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host68 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number68_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host68 = 98813451087679170249640764917084160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host68 Erdos23Certificate90H8Core.tags68_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host68 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number68_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host68 = 5515606161292140334630255140864000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host68 Erdos23Certificate90H8Core.tags68_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host68 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number68_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host68 = 6426981343115572500483466708316160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host68 Erdos23Certificate90H8Core.tags68_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host68 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number68_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host68 = -71703037433874073205093890733629440 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host68 Erdos23Certificate90H8Core.tags68_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host68 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number68_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host68 = 1622906235152008992766185347635200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host68 Erdos23Certificate90H8Core.tags68_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host68 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number68_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host68 = 230803824531347371861492143003586560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host68 Erdos23Certificate90H8Core.tags68_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host68 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number68_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host68 = -11615060481643068665530052270776320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host68 Erdos23Certificate90H8Core.tags68_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host68 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number68_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host68 = 2404770247698278953450212011581440 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host68 Erdos23Certificate90H8Core.tags68_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host68 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number68_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host68 = -122691861738864059601848766958080000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host68 Erdos23Certificate90H8Core.tags68_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host68 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number68_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host68 = 42585372146172649336553495465164800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host68 Erdos23Certificate90H8Core.tags68_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host68 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number68_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host68 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host68 = -153424486788779828551710525544800000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost68
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host68 = -263371700061273185242628255389440 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host68).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked69 : score (matrix 8 0x410408b) < 0 := by
  have padded : Erdos23Certificate90H8Core.host69 = matrix 8 0x410408b :=
    Erdos23Certificate90H8.padded_eq 0x410408b Erdos23Certificate90H8Core.padding69 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host69 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host69 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags69_2, Erdos23Certificate90H8Core.tagOK69_2, Erdos23Certificate90H8Core.tagLabel69_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host69 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags69_3, Erdos23Certificate90H8Core.tagOK69_3, Erdos23Certificate90H8Core.tagLabel69_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host69 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags69_4, Erdos23Certificate90H8Core.tagOK69_4, Erdos23Certificate90H8Core.tagLabel69_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host69 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags69_5, Erdos23Certificate90H8Core.tagOK69_5, Erdos23Certificate90H8Core.tagLabel69_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host69 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags69_6, Erdos23Certificate90H8Core.tagOK69_6, Erdos23Certificate90H8Core.tagLabel69_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host69 = 1345937067283922421073920000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host69 tags4 tags5).trans Erdos23Certificate90H8Core.number69_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host69 = -34532721303380213760000000000000000 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host69 tags5).trans Erdos23Certificate90H8Core.number69_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host69 = -1476635571860420303861760000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host69 tags6).trans Erdos23Certificate90H8Core.number69_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host69 = -671594161976247776831962835429376000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host69 tags6).trans Erdos23Certificate90H8Core.number69_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host69 = 2564173311898928523765213502503936000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host69 tags6).trans Erdos23Certificate90H8Core.number69_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host69 = -297879829967446793256960000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host69 tags6).trans Erdos23Certificate90H8Core.number69_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host69 = 438607221955876164280320000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host69 tags6).trans Erdos23Certificate90H8Core.number69_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host69 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host69 tags6).trans Erdos23Certificate90H8Core.number69_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host69 = -42028119961966554071040000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host69 tags6).trans Erdos23Certificate90H8Core.number69_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host69 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host69 Erdos23Certificate90H8Core.tags69_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host69 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number69_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host69 = 1178100629151297571688292525301309440 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host69 Erdos23Certificate90H8Core.tags69_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host69 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number69_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host69 = 71110552599700022907785608976793600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host69 Erdos23Certificate90H8Core.tags69_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host69 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number69_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host69 = 704664893478004009575434368273244160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host69 Erdos23Certificate90H8Core.tags69_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host69 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number69_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host69 = -279067988402350612207931278866800640 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host69 Erdos23Certificate90H8Core.tags69_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host69 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number69_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host69 = 78217439917334951617722439782912000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host69 Erdos23Certificate90H8Core.tags69_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host69 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number69_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host69 = -1089084946622346724300076339648593920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host69 Erdos23Certificate90H8Core.tags69_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host69 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number69_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host69 = 598339478037516321431665234732400640 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host69 Erdos23Certificate90H8Core.tags69_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host69 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number69_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host69 = 44606204204445247428349298531696640 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host69 Erdos23Certificate90H8Core.tags69_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host69 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number69_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host69 = -338667421256812697290025093155123200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host69 Erdos23Certificate90H8Core.tags69_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host69 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number69_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host69 = -497855452151798919537568288682803200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host69 Erdos23Certificate90H8Core.tags69_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host69 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number69_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host69 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host69 = -2296673791184648735489546920727539200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost69
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host69 = -263206160394096838167778407943680 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host69).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
