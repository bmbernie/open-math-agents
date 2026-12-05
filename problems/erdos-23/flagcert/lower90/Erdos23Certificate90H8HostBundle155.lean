import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreQuad54Proof
import Erdos23Certificate90H8CoreQuad53Proof
import Erdos23Certificate90H8CoreBoost51Proof
import Erdos23Certificate90H8CoreHalf50Proof
import Erdos23Certificate90H8CoreBoost49Proof
import Erdos23Certificate90H8CoreQuad48Proof
import Erdos23Certificate90H8CoreBoost47Proof
import Erdos23Certificate90H8CoreHalf46Proof
import Erdos23Certificate90H8CoreQuad44Proof
import Erdos23Certificate90H8CoreBoost41Proof
import Erdos23Certificate90H8CoreBoost38Proof
import Erdos23Certificate90H8CoreHost155Pairs
import Erdos23Certificate90H8CoreHost155Grams
import Erdos23Certificate90H8WideWindow150
import Erdos23Certificate90H8CoreHost156Pairs
import Erdos23Certificate90H8CoreHost156Grams
import Erdos23Certificate90H8CoreHost157Pairs
import Erdos23Certificate90H8CoreHost157Grams
import Erdos23Certificate90H8CoreHost158Pairs
import Erdos23Certificate90H8CoreHost158Grams
import Erdos23Certificate90H8CoreHost159Pairs
import Erdos23Certificate90H8CoreHost159Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked155 : score (matrix 8 0x811b13) < 0 := by
  have padded : Erdos23Certificate90H8Core.host155 = matrix 8 0x811b13 :=
    Erdos23Certificate90H8.padded_eq 0x811b13 Erdos23Certificate90H8Core.padding155 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host155 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host155 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags155_2, Erdos23Certificate90H8Core.tagOK155_2, Erdos23Certificate90H8Core.tagLabel155_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host155 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags155_3, Erdos23Certificate90H8Core.tagOK155_3, Erdos23Certificate90H8Core.tagLabel155_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host155 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags155_4, Erdos23Certificate90H8Core.tagOK155_4, Erdos23Certificate90H8Core.tagLabel155_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host155 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags155_5, Erdos23Certificate90H8Core.tagOK155_5, Erdos23Certificate90H8Core.tagLabel155_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host155 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags155_6, Erdos23Certificate90H8Core.tagOK155_6, Erdos23Certificate90H8Core.tagLabel155_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host155 = 970124180932474017601536000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host155 tags4 tags5).trans Erdos23Certificate90H8Core.number155_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host155 = -69065442606760427520000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host155 Erdos23Certificate90H8Core.tags155_5 Erdos23Certificate90H8Core.tagOK155_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host155 tags5).trans (hs.trans Erdos23Certificate90H8Core.number155_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host155 = -1292768301123834881955840000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host155 tags6).trans Erdos23Certificate90H8Core.number155_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host155 = 780709016461195729797120000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host155 tags6).trans Erdos23Certificate90H8Core.number155_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host155 = 378363622745299346749440000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host155 tags6).trans Erdos23Certificate90H8Core.number155_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host155 = -588436438409467618037760000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host155 tags6).trans Erdos23Certificate90H8Core.number155_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host155 = -587417192205141020405760000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host155 tags6).trans Erdos23Certificate90H8Core.number155_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host155 = -38697088506045770465280000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host155 tags6).trans Erdos23Certificate90H8Core.number155_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host155 = 124533861297799293204480000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host155 tags6).trans Erdos23Certificate90H8Core.number155_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host155 = 56603872597211007000974370944778240 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host155 Erdos23Certificate90H8Core.tags155_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host155 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number155_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host155 = -1156931105817809533589661190080983040 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host155 Erdos23Certificate90H8Core.tags155_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host155 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number155_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host155 = -22512805092314829151352063675596800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host155 symm Erdos23Certificate90H8Core.tags155_2 Erdos23Certificate90H8Core.tagOK155_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host155 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number155_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host155 = 455899503925522079035854382026547200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host155 Erdos23Certificate90H8Core.tags155_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host155 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number155_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host155 = -51131926485194652869752262059008000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host155 Erdos23Certificate90H8Core.tags155_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host155 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number155_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host155 = -81577114626308290224237896985907200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host155 symm Erdos23Certificate90H8Core.tags155_3 Erdos23Certificate90H8Core.tagOK155_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host155 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number155_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host155 = 773842496620358080660086028743598080 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host155 Erdos23Certificate90H8Core.tags155_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host155 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number155_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host155 = 506212998058271189182844432652779520 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host155 Erdos23Certificate90H8Core.tags155_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host155 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number155_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host155 = -106199288493847943608162324838246400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host155 Erdos23Certificate90H8Core.tags155_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host155 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number155_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host155 = 170811503262523648455261581859840000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host155 symm Erdos23Certificate90H8Core.tags155_3 Erdos23Certificate90H8Core.tagOK155_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host155 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number155_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host155 = -593868193062348841229239782241075200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host155 symm Erdos23Certificate90H8Core.tags155_3 Erdos23Certificate90H8Core.tagOK155_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host155 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number155_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host155 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host155 = 371241050713430690290807610988825600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost155
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host155 = -262789814988727078641112664448000 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host155).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked156 : score (matrix 8 0x1011b13) < 0 := by
  have padded : Erdos23Certificate90H8Core.host156 = matrix 8 0x1011b13 :=
    Erdos23Certificate90H8.padded_eq 0x1011b13 Erdos23Certificate90H8Core.padding156 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host156 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host156 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags156_2, Erdos23Certificate90H8Core.tagOK156_2, Erdos23Certificate90H8Core.tagLabel156_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host156 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags156_3, Erdos23Certificate90H8Core.tagOK156_3, Erdos23Certificate90H8Core.tagLabel156_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host156 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags156_4, Erdos23Certificate90H8Core.tagOK156_4, Erdos23Certificate90H8Core.tagLabel156_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host156 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags156_5, Erdos23Certificate90H8Core.tagOK156_5, Erdos23Certificate90H8Core.tagLabel156_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host156 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags156_6, Erdos23Certificate90H8Core.tagOK156_6, Erdos23Certificate90H8Core.tagLabel156_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host156 = 1080948713028869938176000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host156 tags4 tags5).trans Erdos23Certificate90H8Core.number156_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host156 = -34532721303380213760000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host156 Erdos23Certificate90H8Core.tags156_5 Erdos23Certificate90H8Core.tagOK156_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host156 tags5).trans (hs.trans Erdos23Certificate90H8Core.number156_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host156 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host156 tags6).trans Erdos23Certificate90H8Core.number156_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host156 = -611082555927221347200000000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host156 tags6).trans Erdos23Certificate90H8Core.number156_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host156 = -728939350648422488171520000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host156 tags6).trans Erdos23Certificate90H8Core.number156_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host156 = 2133996464508295575767040000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host156 tags6).trans Erdos23Certificate90H8Core.number156_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host156 = -786820098522466981969920000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host156 tags6).trans Erdos23Certificate90H8Core.number156_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host156 = 21858519031808407280640000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host156 tags6).trans Erdos23Certificate90H8Core.number156_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host156 = -339660101145639241820160000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host156 tags6).trans Erdos23Certificate90H8Core.number156_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host156 = -59941693066820351700463295628072960 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host156 Erdos23Certificate90H8Core.tags156_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host156 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number156_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host156 = 169093410054338181660076815346483200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host156 Erdos23Certificate90H8Core.tags156_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host156 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number156_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host156 = 18540143234162044011524616015052800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host156 symm Erdos23Certificate90H8Core.tags156_2 Erdos23Certificate90H8Core.tagOK156_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host156 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number156_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host156 = 75460802517146838850759923070464000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host156 Erdos23Certificate90H8Core.tags156_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host156 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number156_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host156 = 236380964349610108418690504013680640 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host156 Erdos23Certificate90H8Core.tags156_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host156 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number156_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host156 = 38431537042580055445751939792332800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host156 symm Erdos23Certificate90H8Core.tags156_3 Erdos23Certificate90H8Core.tagOK156_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host156 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number156_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host156 = -440070818248492923688512054917713920 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host156 Erdos23Certificate90H8Core.tags156_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host156 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number156_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host156 = 96754994148203449339535756217999360 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host156 Erdos23Certificate90H8Core.tags156_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host156 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number156_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host156 = -117517150408311005826330435472481280 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host156 Erdos23Certificate90H8Core.tags156_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host156 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number156_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host156 = 51331691790554887896747902406144000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host156 symm Erdos23Certificate90H8Core.tags156_3 Erdos23Certificate90H8Core.tagOK156_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host156 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number156_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host156 = -39911518009636227235646494565990400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host156 symm Erdos23Certificate90H8Core.tags156_3 Erdos23Certificate90H8Core.tagOK156_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host156 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number156_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host156 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host156 = 315283582018953705335930063320377600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost156
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host156 = -262949871708657427678760401724160 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host156).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked157 : score (matrix 8 0x2011b13) < 0 := by
  have padded : Erdos23Certificate90H8Core.host157 = matrix 8 0x2011b13 :=
    Erdos23Certificate90H8.padded_eq 0x2011b13 Erdos23Certificate90H8Core.padding157 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host157 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host157 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags157_2, Erdos23Certificate90H8Core.tagOK157_2, Erdos23Certificate90H8Core.tagLabel157_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host157 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags157_3, Erdos23Certificate90H8Core.tagOK157_3, Erdos23Certificate90H8Core.tagLabel157_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host157 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags157_4, Erdos23Certificate90H8Core.tagOK157_4, Erdos23Certificate90H8Core.tagLabel157_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host157 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags157_5, Erdos23Certificate90H8Core.tagOK157_5, Erdos23Certificate90H8Core.tagLabel157_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host157 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags157_6, Erdos23Certificate90H8Core.tagOK157_6, Erdos23Certificate90H8Core.tagLabel157_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host157 = 656965870960592928430080000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host157 tags4 tags5).trans Erdos23Certificate90H8Core.number157_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host157 = -34532721303380213760000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host157 Erdos23Certificate90H8Core.tags157_5 Erdos23Certificate90H8Core.tagOK157_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host157 tags5).trans (hs.trans Erdos23Certificate90H8Core.number157_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host157 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host157 tags6).trans Erdos23Certificate90H8Core.number157_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host157 = 595228250159787856053488873283072000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host157 tags6).trans Erdos23Certificate90H8Core.number157_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host157 = 175749206216580412416000000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host157 tags6).trans Erdos23Certificate90H8Core.number157_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host157 = 1463919904935260493557760000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host157 tags6).trans Erdos23Certificate90H8Core.number157_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host157 = -647078955663811442365440000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host157 tags6).trans Erdos23Certificate90H8Core.number157_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host157 = 21858519031808407280640000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host157 tags6).trans Erdos23Certificate90H8Core.number157_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host157 = -557212591876287411187200000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host157 tags6).trans Erdos23Certificate90H8Core.number157_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host157 = -91517966922668569322167329360445440 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host157 Erdos23Certificate90H8Core.tags157_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host157 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number157_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host157 = -480928614828747004963878434566686720 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host157 Erdos23Certificate90H8Core.tags157_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host157 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number157_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host157 = 27465508522746636474682025828352000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host157 symm Erdos23Certificate90H8Core.tags157_2 Erdos23Certificate90H8Core.tagOK157_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host157 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number157_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host157 = -603846164368199246932053255212052480 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host157 Erdos23Certificate90H8Core.tags157_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host157 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number157_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host157 = -34306795589167914118541934935470080 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host157 Erdos23Certificate90H8Core.tags157_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host157 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number157_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host157 = -50476581327548359246472799838617600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host157 symm Erdos23Certificate90H8Core.tags157_3 Erdos23Certificate90H8Core.tagOK157_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host157 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number157_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host157 = 257407281389377569424822936079523840 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host157 Erdos23Certificate90H8Core.tags157_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host157 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number157_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host157 = -202609818475301479650916385530920960 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host157 Erdos23Certificate90H8Core.tags157_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host157 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number157_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host157 = 78397195788412863682712235110615040 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host157 Erdos23Certificate90H8Core.tags157_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host157 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number157_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host157 = 127265994708412506138055294918502400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host157 symm Erdos23Certificate90H8Core.tags157_3 Erdos23Certificate90H8Core.tagOK157_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host157 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number157_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host157 = -264748291118076068024346571161600000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host157 symm Erdos23Certificate90H8Core.tags157_3 Erdos23Certificate90H8Core.tagOK157_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host157 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number157_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host157 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host157 = -437262230353005629965002276782438400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost157
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host157 = -263000113213666077777622168166400 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host157).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked158 : score (matrix 8 0x8011b13) < 0 := by
  have padded : Erdos23Certificate90H8Core.host158 = matrix 8 0x8011b13 :=
    Erdos23Certificate90H8.padded_eq 0x8011b13 Erdos23Certificate90H8Core.padding158 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host158 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host158 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags158_2, Erdos23Certificate90H8Core.tagOK158_2, Erdos23Certificate90H8Core.tagLabel158_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host158 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags158_3, Erdos23Certificate90H8Core.tagOK158_3, Erdos23Certificate90H8Core.tagLabel158_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host158 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags158_4, Erdos23Certificate90H8Core.tagOK158_4, Erdos23Certificate90H8Core.tagLabel158_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host158 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags158_5, Erdos23Certificate90H8Core.tagOK158_5, Erdos23Certificate90H8Core.tagLabel158_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host158 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags158_6, Erdos23Certificate90H8Core.tagOK158_6, Erdos23Certificate90H8Core.tagLabel158_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host158 = 336332893514301900260352000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host158 tags4 tags5).trans Erdos23Certificate90H8Core.number158_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host158 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host158 Erdos23Certificate90H8Core.tags158_5 Erdos23Certificate90H8Core.tagOK158_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host158 tags5).trans (hs.trans Erdos23Certificate90H8Core.number158_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host158 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host158 tags6).trans Erdos23Certificate90H8Core.number158_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host158 = -690816774782034850956802758014976000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host158 tags6).trans Erdos23Certificate90H8Core.number158_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host158 = -23405889352050477296640000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host158 tags6).trans Erdos23Certificate90H8Core.number158_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host158 = -101565573043133063208960000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host158 tags6).trans Erdos23Certificate90H8Core.number158_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host158 = 21009051559341635328000000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host158 tags6).trans Erdos23Certificate90H8Core.number158_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host158 = 376869535344663536609280000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host158 tags6).trans Erdos23Certificate90H8Core.number158_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host158 = -149842970727948301334458030000128000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host158 tags6).trans Erdos23Certificate90H8Core.number158_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host158 = 224909347195945027462371915586775040 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host158 Erdos23Certificate90H8Core.tags158_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host158 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number158_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host158 = -195574214176296275311762304135669760 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host158 Erdos23Certificate90H8Core.tags158_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host158 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number158_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host158 = -41387531777114030484697226251468800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host158 symm Erdos23Certificate90H8Core.tags158_2 Erdos23Certificate90H8Core.tagOK158_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host158 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number158_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host158 = 16191776914244610262452404015800320 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host158 Erdos23Certificate90H8Core.tags158_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host158 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number158_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host158 = -235416641608959984313192809711144960 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host158 Erdos23Certificate90H8Core.tags158_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host158 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number158_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host158 = -31485142448056875244752816582297600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host158 symm Erdos23Certificate90H8Core.tags158_3 Erdos23Certificate90H8Core.tagOK158_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host158 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number158_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host158 = -248809797209664743015073853212180480 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host158 Erdos23Certificate90H8Core.tags158_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host158 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number158_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host158 = 622451768568561170756254980698480640 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host158 Erdos23Certificate90H8Core.tags158_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host158 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number158_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host158 = -37361247938665869505192945146455040 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host158 Erdos23Certificate90H8Core.tags158_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host158 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number158_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host158 = 49028015031241166844440635464192000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host158 symm Erdos23Certificate90H8Core.tags158_3 Erdos23Certificate90H8Core.tagOK158_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host158 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number158_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host158 = -58427153015971755420030489654067200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host158 symm Erdos23Certificate90H8Core.tags158_3 Erdos23Certificate90H8Core.tagOK158_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host158 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number158_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host158 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host158 = 167037644081932972387526565575481600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost158
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host158 = -262903869664206180884731367658240 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host158).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked159 : score (matrix 8 0x31b13) < 0 := by
  have padded : Erdos23Certificate90H8Core.host159 = matrix 8 0x31b13 :=
    Erdos23Certificate90H8.padded_eq 0x31b13 Erdos23Certificate90H8Core.padding159 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host159 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host159 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags159_2, Erdos23Certificate90H8Core.tagOK159_2, Erdos23Certificate90H8Core.tagLabel159_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host159 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags159_3, Erdos23Certificate90H8Core.tagOK159_3, Erdos23Certificate90H8Core.tagLabel159_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host159 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags159_4, Erdos23Certificate90H8Core.tagOK159_4, Erdos23Certificate90H8Core.tagLabel159_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host159 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags159_5, Erdos23Certificate90H8Core.tagOK159_5, Erdos23Certificate90H8Core.tagLabel159_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host159 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags159_6, Erdos23Certificate90H8Core.tagOK159_6, Erdos23Certificate90H8Core.tagLabel159_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host159 = 328572776434381610858496000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host159 tags4 tags5).trans Erdos23Certificate90H8Core.number159_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host159 = -69065442606760427520000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host159 Erdos23Certificate90H8Core.tags159_5 Erdos23Certificate90H8Core.tagOK159_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host159 tags5).trans (hs.trans Erdos23Certificate90H8Core.number159_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host159 = -1292768301123834881955840000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host159 tags6).trans Erdos23Certificate90H8Core.number159_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host159 = 2291512678435430672302080000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host159 tags6).trans Erdos23Certificate90H8Core.number159_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host159 = -560107686152139450716160000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host159 tags6).trans Erdos23Certificate90H8Core.number159_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host159 = -1340873513029503865906128571926528000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host159 tags6).trans Erdos23Certificate90H8Core.number159_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host159 = -48676879987523880744960000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host159 tags6).trans Erdos23Certificate90H8Core.number159_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host159 = 247242379708987755079680000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host159 tags6).trans Erdos23Certificate90H8Core.number159_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host159 = 757019666691311474626560000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host159 tags6).trans Erdos23Certificate90H8Core.number159_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host159 = -101955137548034334244828278118901760 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host159 Erdos23Certificate90H8Core.tags159_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host159 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number159_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host159 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host159 Erdos23Certificate90H8Core.tags159_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host159 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number159_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host159 = -39916884677402154035655836953804800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host159 symm Erdos23Certificate90H8Core.tags159_2 Erdos23Certificate90H8Core.tagOK159_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host159 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number159_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host159 = 1074116699313759988938027778447134720 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host159 Erdos23Certificate90H8Core.tags159_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host159 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number159_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host159 = 381177458709033457869713158307143680 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host159 Erdos23Certificate90H8Core.tags159_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host159 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number159_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host159 = -216365118332531045903259821888716800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host159 symm Erdos23Certificate90H8Core.tags159_3 Erdos23Certificate90H8Core.tagOK159_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host159 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number159_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host159 = -1480343762733098494126503779879178240 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host159 Erdos23Certificate90H8Core.tags159_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host159 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number159_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host159 = -795685446650074670367228036087275520 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host159 Erdos23Certificate90H8Core.tags159_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host159 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number159_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host159 = 290327912671006224202270104499276800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host159 Erdos23Certificate90H8Core.tags159_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host159 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number159_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host159 = -27622379815341441083843613541171200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host159 symm Erdos23Certificate90H8Core.tags159_3 Erdos23Certificate90H8Core.tagOK159_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host159 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number159_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host159 = 31736608044697279257246159210086400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host159 symm Erdos23Certificate90H8Core.tags159_3 Erdos23Certificate90H8Core.tagOK159_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host159 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number159_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host159 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host159 = 571411791495551911292941835079705600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost159
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host159 = -262581152084272177392902852229120 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host159).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
