import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreHost015Pairs
import Erdos23Certificate90H8CoreHost015Grams
import Erdos23Certificate90H8WideWindow015
import Erdos23Certificate90H8CoreHost016Pairs
import Erdos23Certificate90H8CoreHost016Grams
import Erdos23Certificate90H8CoreHost017Pairs
import Erdos23Certificate90H8CoreHost017Grams
import Erdos23Certificate90H8CoreHost018Pairs
import Erdos23Certificate90H8CoreHost018Grams
import Erdos23Certificate90H8CoreHost019Pairs
import Erdos23Certificate90H8CoreHost019Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked15 : score (matrix 8 0x10461) < 0 := by
  have padded : Erdos23Certificate90H8Core.host15 = matrix 8 0x10461 :=
    Erdos23Certificate90H8.padded_eq 0x10461 Erdos23Certificate90H8Core.padding15 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host15 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host15 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags15_2, Erdos23Certificate90H8Core.tagOK15_2, Erdos23Certificate90H8Core.tagLabel15_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host15 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags15_3, Erdos23Certificate90H8Core.tagOK15_3, Erdos23Certificate90H8Core.tagLabel15_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host15 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags15_4, Erdos23Certificate90H8Core.tagOK15_4, Erdos23Certificate90H8Core.tagLabel15_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host15 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags15_5, Erdos23Certificate90H8Core.tagOK15_5, Erdos23Certificate90H8Core.tagLabel15_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host15 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags15_6, Erdos23Certificate90H8Core.tagOK15_6, Erdos23Certificate90H8Core.tagLabel15_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host15 = -568868837990108288726016000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host15 tags4 tags5).trans Erdos23Certificate90H8Core.number15_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host15 = 146764065539365908480000000000000000 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host15 tags5).trans Erdos23Certificate90H8Core.number15_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host15 = -3305353712984866635079680000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host15 tags6).trans Erdos23Certificate90H8Core.number15_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host15 = 568732222396047057507196602808320000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host15 tags6).trans Erdos23Certificate90H8Core.number15_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host15 = 617648883605997447536640000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host15 tags6).trans Erdos23Certificate90H8Core.number15_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host15 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host15 tags6).trans Erdos23Certificate90H8Core.number15_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host15 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host15 tags6).trans Erdos23Certificate90H8Core.number15_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host15 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host15 tags6).trans Erdos23Certificate90H8Core.number15_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host15 = -178729510104336450631680000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host15 tags6).trans Erdos23Certificate90H8Core.number15_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host15 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host15 Erdos23Certificate90H8Core.tags15_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host15 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number15_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host15 = 148319673395727224203600177595842560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host15 Erdos23Certificate90H8Core.tags15_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host15 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number15_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host15 = 52354025321815256118216850376294400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host15 Erdos23Certificate90H8Core.tags15_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host15 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number15_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host15 = 1717907416029898765003183567991869440 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host15 Erdos23Certificate90H8Core.tags15_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host15 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number15_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host15 = 2068816662173063598244001799966720 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host15 Erdos23Certificate90H8Core.tags15_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host15 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number15_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host15 = 87239404745409589370427050789529600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host15 Erdos23Certificate90H8Core.tags15_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host15 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number15_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host15 = 1077280781846712298698477374487982080 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host15 Erdos23Certificate90H8Core.tags15_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host15 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number15_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host15 = 306835676611687666558065097648005120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host15 Erdos23Certificate90H8Core.tags15_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host15 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number15_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host15 = 66505578974641113271238643396572160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host15 Erdos23Certificate90H8Core.tags15_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host15 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number15_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host15 = -7499871525187472612187363743232000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host15 Erdos23Certificate90H8Core.tags15_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host15 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number15_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host15 = -198842610121961748180528731199897600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host15 Erdos23Certificate90H8Core.tags15_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host15 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number15_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host15 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host15 = -532625258652408313915889907623174400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost15
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host15 = -263256249393518800692635671921920 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host15).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked16 : score (matrix 8 0x410461) < 0 := by
  have padded : Erdos23Certificate90H8Core.host16 = matrix 8 0x410461 :=
    Erdos23Certificate90H8.padded_eq 0x410461 Erdos23Certificate90H8Core.padding16 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host16 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host16 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags16_2, Erdos23Certificate90H8Core.tagOK16_2, Erdos23Certificate90H8Core.tagLabel16_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host16 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags16_3, Erdos23Certificate90H8Core.tagOK16_3, Erdos23Certificate90H8Core.tagLabel16_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host16 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags16_4, Erdos23Certificate90H8Core.tagOK16_4, Erdos23Certificate90H8Core.tagLabel16_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host16 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags16_5, Erdos23Certificate90H8Core.tagOK16_5, Erdos23Certificate90H8Core.tagLabel16_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host16 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags16_6, Erdos23Certificate90H8Core.tagOK16_6, Erdos23Certificate90H8Core.tagLabel16_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host16 = -164966076237792140365824000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host16 tags4 tags5).trans Erdos23Certificate90H8Core.number16_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host16 = -17266360651690106880000000000000000 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host16 tags5).trans Erdos23Certificate90H8Core.number16_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host16 = 7976338946672073889443840000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host16 tags6).trans Erdos23Certificate90H8Core.number16_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host16 = -4443659262413980391293613835651072000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host16 tags6).trans Erdos23Certificate90H8Core.number16_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host16 = 0 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host16 tags6).trans Erdos23Certificate90H8Core.number16_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host16 = 1469411925232766693713920000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host16 tags6).trans Erdos23Certificate90H8Core.number16_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host16 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host16 tags6).trans Erdos23Certificate90H8Core.number16_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host16 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host16 tags6).trans Erdos23Certificate90H8Core.number16_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host16 = -1228213285773267786854400000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host16 tags6).trans Erdos23Certificate90H8Core.number16_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host16 = 0 := by
    exact (blockEq9 Erdos23Certificate90H8Core.host16 symm tags4).trans Erdos23Certificate90H8Core.number16_Grams0
  have bb10 : block10 Erdos23Certificate90H8Core.host16 = 492726815015514616423248825222144000 := by
    exact (blockEq10 Erdos23Certificate90H8Core.host16 symm tags4).trans Erdos23Certificate90H8Core.number16_Grams1
  have bb11 : block11 Erdos23Certificate90H8Core.host16 = 117161934866508350282545043885260800 := by
    exact (blockEq11 Erdos23Certificate90H8Core.host16 symm tags2).trans Erdos23Certificate90H8Core.number16_Grams2
  have bb12 : block12 Erdos23Certificate90H8Core.host16 = -758342016089946264519731783112376320 := by
    exact (blockEq12 Erdos23Certificate90H8Core.host16 symm tags4).trans Erdos23Certificate90H8Core.number16_Grams3
  have bb13 : block13 Erdos23Certificate90H8Core.host16 = 18493889825910981538330245754675200 := by
    exact (blockEq13 Erdos23Certificate90H8Core.host16 symm tags4).trans Erdos23Certificate90H8Core.number16_Grams4
  have bb14 : block14 Erdos23Certificate90H8Core.host16 = 166687745475615629579073283300761600 := by
    exact (blockEq14 Erdos23Certificate90H8Core.host16 symm tags3).trans Erdos23Certificate90H8Core.number16_Grams5
  have bb15 : block15 Erdos23Certificate90H8Core.host16 = 383332798989457045915303077437030400 := by
    exact (blockEq15 Erdos23Certificate90H8Core.host16 symm tags4).trans Erdos23Certificate90H8Core.number16_Grams6
  have bb16 : block16 Erdos23Certificate90H8Core.host16 = -1279858289495349723037988721301831680 := by
    exact (blockEq16 Erdos23Certificate90H8Core.host16 symm tags4).trans Erdos23Certificate90H8Core.number16_Grams7
  have bb17 : block17 Erdos23Certificate90H8Core.host16 = -391560392283329841322574088814940160 := by
    exact (blockEq17 Erdos23Certificate90H8Core.host16 symm tags4).trans Erdos23Certificate90H8Core.number16_Grams8
  have bb18 : block18 Erdos23Certificate90H8Core.host16 = -200849471919168927651354786968678400 := by
    exact (blockEq18 Erdos23Certificate90H8Core.host16 symm tags3).trans Erdos23Certificate90H8Core.number16_Grams9
  have bb19 : block19 Erdos23Certificate90H8Core.host16 = -473516505068480530522363555990732800 := by
    exact (blockEq19 Erdos23Certificate90H8Core.host16 symm tags3).trans Erdos23Certificate90H8Core.number16_Grams10
  have bb20 : block20 Erdos23Certificate90H8Core.host16 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host16 = -1666185857998367580013264504389964800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost16
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host16 = -263461853526085564854800629724160 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host16).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked17 : score (matrix 8 0x810461) < 0 := by
  have padded : Erdos23Certificate90H8Core.host17 = matrix 8 0x810461 :=
    Erdos23Certificate90H8.padded_eq 0x810461 Erdos23Certificate90H8Core.padding17 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host17 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host17 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags17_2, Erdos23Certificate90H8Core.tagOK17_2, Erdos23Certificate90H8Core.tagLabel17_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host17 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags17_3, Erdos23Certificate90H8Core.tagOK17_3, Erdos23Certificate90H8Core.tagLabel17_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host17 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags17_4, Erdos23Certificate90H8Core.tagOK17_4, Erdos23Certificate90H8Core.tagLabel17_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host17 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags17_5, Erdos23Certificate90H8Core.tagOK17_5, Erdos23Certificate90H8Core.tagLabel17_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host17 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags17_6, Erdos23Certificate90H8Core.tagOK17_6, Erdos23Certificate90H8Core.tagLabel17_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host17 = -203799523695241932057600000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host17 tags4 tags5).trans Erdos23Certificate90H8Core.number17_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host17 = 56115672117992847360000000000000000 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host17 tags5).trans Erdos23Certificate90H8Core.number17_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host17 = -1568569207228713014814720000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host17 tags6).trans Erdos23Certificate90H8Core.number17_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host17 = -1681736509914128487135031275141120000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host17 tags6).trans Erdos23Certificate90H8Core.number17_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host17 = 2418381100540964046929919743333376000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host17 tags6).trans Erdos23Certificate90H8Core.number17_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host17 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host17 tags6).trans Erdos23Certificate90H8Core.number17_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host17 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host17 tags6).trans Erdos23Certificate90H8Core.number17_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host17 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host17 tags6).trans Erdos23Certificate90H8Core.number17_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host17 = -178933157036596743991212922343424000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host17 tags6).trans Erdos23Certificate90H8Core.number17_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host17 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host17 Erdos23Certificate90H8Core.tags17_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host17 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number17_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host17 = -3750006329028319008845023126548480 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host17 Erdos23Certificate90H8Core.tags17_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host17 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number17_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host17 = 58523435124569241282320700048998400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host17 Erdos23Certificate90H8Core.tags17_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host17 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number17_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host17 = 439346241143471205655358768389693440 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host17 Erdos23Certificate90H8Core.tags17_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host17 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number17_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host17 = -73685971177841215247024203613614080 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host17 Erdos23Certificate90H8Core.tags17_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host17 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number17_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host17 = 87239404745409589370427050789529600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host17 Erdos23Certificate90H8Core.tags17_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host17 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number17_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host17 = 1406583543365492364565199539234836480 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host17 Erdos23Certificate90H8Core.tags17_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host17 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number17_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host17 = 211079750052440154288102028584837120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host17 Erdos23Certificate90H8Core.tags17_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host17 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number17_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host17 = -162020391593848876188126973221918720 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host17 Erdos23Certificate90H8Core.tags17_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host17 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number17_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host17 = -218642286316238079281967568328294400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host17 Erdos23Certificate90H8Core.tags17_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host17 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number17_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host17 = -12737893651058912840402428447948800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host17 Erdos23Certificate90H8Core.tags17_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host17 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number17_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host17 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host17 = -573657304185637741889589353504659200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost17
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host17 = -263104037993873003191917346256640 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host17).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked18 : score (matrix 8 0x2010461) < 0 := by
  have padded : Erdos23Certificate90H8Core.host18 = matrix 8 0x2010461 :=
    Erdos23Certificate90H8.padded_eq 0x2010461 Erdos23Certificate90H8Core.padding18 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host18 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host18 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags18_2, Erdos23Certificate90H8Core.tagOK18_2, Erdos23Certificate90H8Core.tagLabel18_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host18 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags18_3, Erdos23Certificate90H8Core.tagOK18_3, Erdos23Certificate90H8Core.tagLabel18_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host18 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags18_4, Erdos23Certificate90H8Core.tagOK18_4, Erdos23Certificate90H8Core.tagLabel18_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host18 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags18_5, Erdos23Certificate90H8Core.tagOK18_5, Erdos23Certificate90H8Core.tagLabel18_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host18 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags18_6, Erdos23Certificate90H8Core.tagOK18_6, Erdos23Certificate90H8Core.tagLabel18_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host18 = -311551814418674822479872000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host18 tags4 tags5).trans Erdos23Certificate90H8Core.number18_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host18 = 0 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host18 tags5).trans Erdos23Certificate90H8Core.number18_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host18 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host18 tags6).trans Erdos23Certificate90H8Core.number18_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host18 = -2227000957561701930144086917825536000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host18 tags6).trans Erdos23Certificate90H8Core.number18_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host18 = 1026670419786942128056320000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host18 tags6).trans Erdos23Certificate90H8Core.number18_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host18 = 1754287650196733719664001253094400000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host18 tags6).trans Erdos23Certificate90H8Core.number18_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host18 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host18 tags6).trans Erdos23Certificate90H8Core.number18_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host18 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host18 tags6).trans Erdos23Certificate90H8Core.number18_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host18 = -179139989372956439224320000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host18 tags6).trans Erdos23Certificate90H8Core.number18_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host18 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host18 Erdos23Certificate90H8Core.tags18_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host18 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number18_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host18 = 194512659357069428184199403156183040 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host18 Erdos23Certificate90H8Core.tags18_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host18 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number18_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host18 = 29305600766960237042869735509196800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host18 Erdos23Certificate90H8Core.tags18_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host18 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number18_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host18 = 957293153370364263589470239781765120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host18 Erdos23Certificate90H8Core.tags18_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host18 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number18_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host18 = 61607656877709042599996826656194560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host18 Erdos23Certificate90H8Core.tags18_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host18 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number18_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host18 = 71399222801965216393380533593497600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host18 Erdos23Certificate90H8Core.tags18_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host18 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number18_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host18 = -125959905539329815025013775728885760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host18 Erdos23Certificate90H8Core.tags18_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host18 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number18_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host18 = 330638569636556746738400278349168640 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host18 Erdos23Certificate90H8Core.tags18_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host18 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number18_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host18 = -34096119405005630962687498213754880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host18 Erdos23Certificate90H8Core.tags18_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host18 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number18_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host18 = -167683270979676549269310731837798400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host18 Erdos23Certificate90H8Core.tags18_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host18 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number18_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host18 = -220495435441139866759000526772633600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host18 Erdos23Certificate90H8Core.tags18_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host18 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number18_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host18 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host18 = -1160050758637804483386540556867622400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost18
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host18 = -263318561988754982193737105825280 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host18).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked19 : score (matrix 8 0x8010461) < 0 := by
  have padded : Erdos23Certificate90H8Core.host19 = matrix 8 0x8010461 :=
    Erdos23Certificate90H8.padded_eq 0x8010461 Erdos23Certificate90H8Core.padding19 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host19 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host19 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags19_2, Erdos23Certificate90H8Core.tagOK19_2, Erdos23Certificate90H8Core.tagLabel19_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host19 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags19_3, Erdos23Certificate90H8Core.tagOK19_3, Erdos23Certificate90H8Core.tagLabel19_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host19 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags19_4, Erdos23Certificate90H8Core.tagOK19_4, Erdos23Certificate90H8Core.tagLabel19_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host19 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags19_5, Erdos23Certificate90H8Core.tagOK19_5, Erdos23Certificate90H8Core.tagLabel19_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host19 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags19_6, Erdos23Certificate90H8Core.tagOK19_6, Erdos23Certificate90H8Core.tagLabel19_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host19 = -893437974074443035313152000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host19 tags4 tags5).trans Erdos23Certificate90H8Core.number19_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host19 = 129497704887675801600000000000000000 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host19 tags5).trans Erdos23Certificate90H8Core.number19_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host19 = -1568569207228713014814720000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host19 tags6).trans Erdos23Certificate90H8Core.number19_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host19 = 1548343945850197134604156602808320000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host19 tags6).trans Erdos23Certificate90H8Core.number19_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host19 = 1005707179367236585451520000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host19 tags6).trans Erdos23Certificate90H8Core.number19_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host19 = -1291621805790236339497320280743936000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host19 tags6).trans Erdos23Certificate90H8Core.number19_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host19 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host19 tags6).trans Erdos23Certificate90H8Core.number19_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host19 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host19 tags6).trans Erdos23Certificate90H8Core.number19_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host19 = -465400437028661621329920000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host19 tags6).trans Erdos23Certificate90H8Core.number19_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host19 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host19 Erdos23Certificate90H8Core.tags19_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host19 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number19_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host19 = 516742582203250832950070818859458560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host19 Erdos23Certificate90H8Core.tags19_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host19 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number19_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host19 = 28501436568582284972794039443456000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host19 Erdos23Certificate90H8Core.tags19_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host19 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number19_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host19 = -349775725447257640528141972332933120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host19 Erdos23Certificate90H8Core.tags19_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host19 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number19_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host19 = 63002090802247707883645873401139200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host19 Erdos23Certificate90H8Core.tags19_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host19 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number19_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host19 = -11306152127412115769680167915878400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host19 Erdos23Certificate90H8Core.tags19_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host19 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number19_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host19 = 930321630751175581479200117597306880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host19 Erdos23Certificate90H8Core.tags19_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host19 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number19_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host19 = 366969832269483562681266596724940800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host19 Erdos23Certificate90H8Core.tags19_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host19 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number19_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host19 = 118584232483720490632692239532026880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host19 Erdos23Certificate90H8Core.tags19_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host19 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number19_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host19 = -34404104418795626904059908743475200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host19 Erdos23Certificate90H8Core.tags19_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host19 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number19_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host19 = -470417993636871329984183057193369600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host19 Erdos23Certificate90H8Core.tags19_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host19 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number19_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host19 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host19 = 376999553072234066166415481231635200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost19
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host19 = -263211496586675719415617331308800 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host19).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
