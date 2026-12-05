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
import Erdos23Certificate90H8CoreHost125Pairs
import Erdos23Certificate90H8CoreHost125Grams
import Erdos23Certificate90H8WideWindow120
import Erdos23Certificate90H8CoreHost126Pairs
import Erdos23Certificate90H8CoreHost126Grams
import Erdos23Certificate90H8CoreHost127Pairs
import Erdos23Certificate90H8CoreHost127Grams
import Erdos23Certificate90H8CoreHost128Pairs
import Erdos23Certificate90H8CoreHost128Grams
import Erdos23Certificate90H8CoreHost129Pairs
import Erdos23Certificate90H8CoreHost129Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked125 : score (matrix 8 0x4010713) < 0 := by
  have padded : Erdos23Certificate90H8Core.host125 = matrix 8 0x4010713 :=
    Erdos23Certificate90H8.padded_eq 0x4010713 Erdos23Certificate90H8Core.padding125 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host125 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host125 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags125_2, Erdos23Certificate90H8Core.tagOK125_2, Erdos23Certificate90H8Core.tagLabel125_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host125 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags125_3, Erdos23Certificate90H8Core.tagOK125_3, Erdos23Certificate90H8Core.tagLabel125_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host125 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags125_4, Erdos23Certificate90H8Core.tagOK125_4, Erdos23Certificate90H8Core.tagLabel125_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host125 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags125_5, Erdos23Certificate90H8Core.tagOK125_5, Erdos23Certificate90H8Core.tagLabel125_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host125 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags125_6, Erdos23Certificate90H8Core.tagOK125_6, Erdos23Certificate90H8Core.tagLabel125_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host125 = -744916861248551578008576000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host125 tags4 tags5).trans Erdos23Certificate90H8Core.number125_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host125 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host125 Erdos23Certificate90H8Core.tags125_5 Erdos23Certificate90H8Core.tagOK125_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host125 tags5).trans (hs.trans Erdos23Certificate90H8Core.number125_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host125 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host125 tags6).trans Erdos23Certificate90H8Core.number125_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host125 = 964611501341786478512640000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host125 tags6).trans Erdos23Certificate90H8Core.number125_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host125 = -4164168027200246714880000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host125 tags6).trans Erdos23Certificate90H8Core.number125_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host125 = -807141448653283020021158663327232000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host125 tags6).trans Erdos23Certificate90H8Core.number125_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host125 = 135126275814601597532160000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host125 tags6).trans Erdos23Certificate90H8Core.number125_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host125 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host125 tags6).trans Erdos23Certificate90H8Core.number125_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host125 = -79435169408491113451457877857280000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host125 tags6).trans Erdos23Certificate90H8Core.number125_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host125 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host125 Erdos23Certificate90H8Core.tags125_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host125 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number125_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host125 = -70750438343078079760187038261125120 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host125 Erdos23Certificate90H8Core.tags125_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host125 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number125_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host125 = -13669634460013310433122283523276800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host125 symm Erdos23Certificate90H8Core.tags125_2 Erdos23Certificate90H8Core.tagOK125_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host125 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number125_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host125 = -133129513297774579609957823231569920 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host125 Erdos23Certificate90H8Core.tags125_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host125 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number125_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host125 = -60834623739632700145865664999137280 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host125 Erdos23Certificate90H8Core.tags125_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host125 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number125_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host125 = -41532410035722025315216526733158400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host125 symm Erdos23Certificate90H8Core.tags125_3 Erdos23Certificate90H8Core.tagOK125_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host125 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number125_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host125 = 120004298628456707102993515222487040 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host125 Erdos23Certificate90H8Core.tags125_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host125 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number125_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host125 = -226765615032913349375296679660359680 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host125 Erdos23Certificate90H8Core.tags125_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host125 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number125_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host125 = 69353207017714268609438882965693440 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host125 Erdos23Certificate90H8Core.tags125_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host125 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number125_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host125 = 134303126069618761759667558699673600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host125 symm Erdos23Certificate90H8Core.tags125_3 Erdos23Certificate90H8Core.tagOK125_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host125 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number125_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host125 = 51652390591423270141488267219763200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host125 symm Erdos23Certificate90H8Core.tags125_3 Erdos23Certificate90H8Core.tagOK125_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host125 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number125_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host125 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host125 = 707026057860328061036911117109568000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost125
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host125 = -263024922730858140419216375953920 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host125).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked126 : score (matrix 8 0xc010713) < 0 := by
  have padded : Erdos23Certificate90H8Core.host126 = matrix 8 0xc010713 :=
    Erdos23Certificate90H8.padded_eq 0xc010713 Erdos23Certificate90H8Core.padding126 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host126 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host126 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags126_2, Erdos23Certificate90H8Core.tagOK126_2, Erdos23Certificate90H8Core.tagLabel126_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host126 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags126_3, Erdos23Certificate90H8Core.tagOK126_3, Erdos23Certificate90H8Core.tagLabel126_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host126 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags126_4, Erdos23Certificate90H8Core.tagOK126_4, Erdos23Certificate90H8Core.tagLabel126_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host126 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags126_5, Erdos23Certificate90H8Core.tagOK126_5, Erdos23Certificate90H8Core.tagLabel126_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host126 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags126_6, Erdos23Certificate90H8Core.tagOK126_6, Erdos23Certificate90H8Core.tagLabel126_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host126 = -2320854318558836314619904000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host126 tags4 tags5).trans Erdos23Certificate90H8Core.number126_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host126 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host126 Erdos23Certificate90H8Core.tags126_5 Erdos23Certificate90H8Core.tagOK126_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host126 tags5).trans (hs.trans Erdos23Certificate90H8Core.number126_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host126 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host126 tags6).trans Erdos23Certificate90H8Core.number126_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host126 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host126 tags6).trans Erdos23Certificate90H8Core.number126_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host126 = 1243363998856638175246203522048000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host126 tags6).trans Erdos23Certificate90H8Core.number126_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host126 = -502227243028296103127040000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host126 tags6).trans Erdos23Certificate90H8Core.number126_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host126 = 2437427382781418960486400000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host126 tags6).trans Erdos23Certificate90H8Core.number126_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host126 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host126 tags6).trans Erdos23Certificate90H8Core.number126_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host126 = -4784276412550186703747025002496000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host126 tags6).trans Erdos23Certificate90H8Core.number126_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host126 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host126 Erdos23Certificate90H8Core.tags126_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host126 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number126_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host126 = -1323120289103959246447384678621777920 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host126 Erdos23Certificate90H8Core.tags126_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host126 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number126_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host126 = -96670837984939279983577327937126400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host126 symm Erdos23Certificate90H8Core.tags126_2 Erdos23Certificate90H8Core.tagOK126_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host126 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number126_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host126 = -221234256709274773079222922230169600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host126 Erdos23Certificate90H8Core.tags126_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host126 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number126_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host126 = 349229169066330716970106056578088960 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host126 Erdos23Certificate90H8Core.tags126_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host126 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number126_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host126 = -125187672360332933338157570057011200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host126 symm Erdos23Certificate90H8Core.tags126_3 Erdos23Certificate90H8Core.tagOK126_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host126 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number126_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host126 = 13280455151190289714707538474844160 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host126 Erdos23Certificate90H8Core.tags126_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host126 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number126_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host126 = -699250539667811086433724375355269120 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host126 Erdos23Certificate90H8Core.tags126_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host126 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number126_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host126 = 54917074064301322653306296957214720 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host126 Erdos23Certificate90H8Core.tags126_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host126 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number126_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host126 = 169266972528929185792026085792051200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host126 symm Erdos23Certificate90H8Core.tags126_3 Erdos23Certificate90H8Core.tagOK126_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host126 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number126_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host126 = 497325771061847383960342211759308800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host126 symm Erdos23Certificate90H8Core.tags126_3 Erdos23Certificate90H8Core.tagOK126_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host126 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number126_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host126 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host126 = 528255668457793580670818018910604800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost126
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host126 = -262941857550308238848168683737600 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host126).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked127 : score (matrix 8 0xc084073) < 0 := by
  have padded : Erdos23Certificate90H8Core.host127 = matrix 8 0xc084073 :=
    Erdos23Certificate90H8.padded_eq 0xc084073 Erdos23Certificate90H8Core.padding127 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host127 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host127 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags127_2, Erdos23Certificate90H8Core.tagOK127_2, Erdos23Certificate90H8Core.tagLabel127_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host127 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags127_3, Erdos23Certificate90H8Core.tagOK127_3, Erdos23Certificate90H8Core.tagLabel127_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host127 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags127_4, Erdos23Certificate90H8Core.tagOK127_4, Erdos23Certificate90H8Core.tagLabel127_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host127 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags127_5, Erdos23Certificate90H8Core.tagOK127_5, Erdos23Certificate90H8Core.tagLabel127_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host127 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags127_6, Erdos23Certificate90H8Core.tagOK127_6, Erdos23Certificate90H8Core.tagLabel127_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host127 = -1283272614493470625812480000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host127 tags4 tags5).trans Erdos23Certificate90H8Core.number127_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host127 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host127 Erdos23Certificate90H8Core.tags127_5 Erdos23Certificate90H8Core.tagOK127_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host127 tags5).trans (hs.trans Erdos23Certificate90H8Core.number127_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host127 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host127 tags6).trans Erdos23Certificate90H8Core.number127_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host127 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host127 tags6).trans Erdos23Certificate90H8Core.number127_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host127 = 1204833673587263407173927912683520000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host127 tags6).trans Erdos23Certificate90H8Core.number127_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host127 = -825026147584223971921920000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host127 tags6).trans Erdos23Certificate90H8Core.number127_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host127 = -394688942014249150204976354101248000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host127 tags6).trans Erdos23Certificate90H8Core.number127_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host127 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host127 tags6).trans Erdos23Certificate90H8Core.number127_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host127 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host127 tags6).trans Erdos23Certificate90H8Core.number127_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host127 = -328006982346352385701733630032896000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host127 Erdos23Certificate90H8Core.tags127_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host127 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number127_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host127 = -1838989149737996737035894995936501760 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host127 Erdos23Certificate90H8Core.tags127_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host127 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number127_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host127 = -86068726801429192977778731506073600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host127 symm Erdos23Certificate90H8Core.tags127_2 Erdos23Certificate90H8Core.tagOK127_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host127 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number127_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host127 = 445846093723279275874732854345277440 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host127 Erdos23Certificate90H8Core.tags127_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host127 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number127_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host127 = -246201408946055729951660570616176640 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host127 Erdos23Certificate90H8Core.tags127_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host127 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number127_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host127 = -9518854763860405645231998237081600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host127 symm Erdos23Certificate90H8Core.tags127_3 Erdos23Certificate90H8Core.tagOK127_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host127 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number127_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host127 = 177421381596491840975679925953576960 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host127 Erdos23Certificate90H8Core.tags127_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host127 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number127_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host127 = -1160230715924458808943815816223866880 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host127 Erdos23Certificate90H8Core.tags127_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host127 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number127_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host127 = 24856243995127453569983672065013760 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host127 Erdos23Certificate90H8Core.tags127_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host127 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number127_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host127 = 126775108875760350369399234655948800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host127 symm Erdos23Certificate90H8Core.tags127_3 Erdos23Certificate90H8Core.tagOK127_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host127 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number127_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host127 = 405395439184591397459462660574412800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host127 symm Erdos23Certificate90H8Core.tags127_3 Erdos23Certificate90H8Core.tagOK127_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host127 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number127_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host127 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host127 = 3268036707115572177239562111134208000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost127
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host127 = -518838894534011105532743725241886720 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host127).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked128 : score (matrix 8 0x40713) < 0 := by
  have padded : Erdos23Certificate90H8Core.host128 = matrix 8 0x40713 :=
    Erdos23Certificate90H8.padded_eq 0x40713 Erdos23Certificate90H8Core.padding128 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host128 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host128 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags128_2, Erdos23Certificate90H8Core.tagOK128_2, Erdos23Certificate90H8Core.tagLabel128_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host128 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags128_3, Erdos23Certificate90H8Core.tagOK128_3, Erdos23Certificate90H8Core.tagLabel128_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host128 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags128_4, Erdos23Certificate90H8Core.tagOK128_4, Erdos23Certificate90H8Core.tagLabel128_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host128 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags128_5, Erdos23Certificate90H8Core.tagOK128_5, Erdos23Certificate90H8Core.tagLabel128_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host128 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags128_6, Erdos23Certificate90H8Core.tagOK128_6, Erdos23Certificate90H8Core.tagLabel128_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host128 = 579869943625942531043328000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host128 tags4 tags5).trans Erdos23Certificate90H8Core.number128_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host128 = -34532721303380213760000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host128 Erdos23Certificate90H8Core.tags128_5 Erdos23Certificate90H8Core.tagOK128_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host128 tags5).trans (hs.trans Erdos23Certificate90H8Core.number128_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host128 = -1476635571860420303861760000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host128 tags6).trans Erdos23Certificate90H8Core.number128_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host128 = -1162443170796345627678720000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host128 tags6).trans Erdos23Certificate90H8Core.number128_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host128 = -37049983165044299197440000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host128 tags6).trans Erdos23Certificate90H8Core.number128_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host128 = -297879829967446793256960000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host128 tags6).trans Erdos23Certificate90H8Core.number128_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host128 = -307372284085662065571840000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host128 tags6).trans Erdos23Certificate90H8Core.number128_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host128 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host128 tags6).trans Erdos23Certificate90H8Core.number128_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host128 = -313738177698014967152640000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host128 tags6).trans Erdos23Certificate90H8Core.number128_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host128 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host128 Erdos23Certificate90H8Core.tags128_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host128 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number128_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host128 = -318976518883130282767504697455380480 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host128 Erdos23Certificate90H8Core.tags128_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host128 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number128_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host128 = 14759113396185044031475289943244800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host128 symm Erdos23Certificate90H8Core.tags128_2 Erdos23Certificate90H8Core.tagOK128_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host128 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number128_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host128 = 644044570734888554241168399388815360 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host128 Erdos23Certificate90H8Core.tags128_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host128 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number128_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host128 = 230492902171479124993550091478302720 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host128 Erdos23Certificate90H8Core.tags128_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host128 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number128_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host128 = -7471989083971711423876339845734400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host128 symm Erdos23Certificate90H8Core.tags128_3 Erdos23Certificate90H8Core.tagOK128_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host128 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number128_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host128 = 670782276065223994651749916702617600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host128 Erdos23Certificate90H8Core.tags128_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host128 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number128_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host128 = 741621169017298195477697848573992960 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host128 Erdos23Certificate90H8Core.tags128_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host128 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number128_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host128 = -29915852939356038332550385172352000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host128 Erdos23Certificate90H8Core.tags128_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host128 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number128_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host128 = -45058122207151349661925058538547200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host128 symm Erdos23Certificate90H8Core.tags128_3 Erdos23Certificate90H8Core.tagOK128_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host128 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number128_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host128 = 166811288137165673846317381283020800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host128 symm Erdos23Certificate90H8Core.tags128_3 Erdos23Certificate90H8Core.tagOK128_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host128 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number128_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host128 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host128 = 982429769578310442844742116203897600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost128
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host128 = -263189263430091535187437438122240 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host128).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked129 : score (matrix 8 0x4040713) < 0 := by
  have padded : Erdos23Certificate90H8Core.host129 = matrix 8 0x4040713 :=
    Erdos23Certificate90H8.padded_eq 0x4040713 Erdos23Certificate90H8Core.padding129 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host129 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host129 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags129_2, Erdos23Certificate90H8Core.tagOK129_2, Erdos23Certificate90H8Core.tagLabel129_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host129 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags129_3, Erdos23Certificate90H8Core.tagOK129_3, Erdos23Certificate90H8Core.tagLabel129_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host129 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags129_4, Erdos23Certificate90H8Core.tagOK129_4, Erdos23Certificate90H8Core.tagLabel129_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host129 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags129_5, Erdos23Certificate90H8Core.tagOK129_5, Erdos23Certificate90H8Core.tagLabel129_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host129 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags129_6, Erdos23Certificate90H8Core.tagOK129_6, Erdos23Certificate90H8Core.tagLabel129_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host129 = 90990867314778319494144000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host129 tags4 tags5).trans Erdos23Certificate90H8Core.number129_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host129 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host129 Erdos23Certificate90H8Core.tags129_5 Erdos23Certificate90H8Core.tagOK129_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host129 tags5).trans (hs.trans Erdos23Certificate90H8Core.number129_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host129 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host129 tags6).trans Erdos23Certificate90H8Core.number129_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host129 = -622118153750921498802261770906112000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host129 tags6).trans Erdos23Certificate90H8Core.number129_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host129 = 117191500334776413509058321633792000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host129 tags6).trans Erdos23Certificate90H8Core.number129_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host129 = -255003187775162785136640000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host129 tags6).trans Erdos23Certificate90H8Core.number129_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host129 = 414164339982932188446720000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host129 tags6).trans Erdos23Certificate90H8Core.number129_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host129 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host129 tags6).trans Erdos23Certificate90H8Core.number129_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host129 = 130514406621143108588652862080000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host129 tags6).trans Erdos23Certificate90H8Core.number129_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host129 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host129 Erdos23Certificate90H8Core.tags129_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host129 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number129_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host129 = 73891703425851784227285410584320000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host129 Erdos23Certificate90H8Core.tags129_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host129 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number129_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host129 = -10744453569479030465487610753843200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host129 symm Erdos23Certificate90H8Core.tags129_2 Erdos23Certificate90H8Core.tagOK129_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host129 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number129_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host129 = -52437327169302892603483902984683520 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host129 Erdos23Certificate90H8Core.tags129_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host129 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number129_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host129 = -98911695926888387342106342074941440 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host129 Erdos23Certificate90H8Core.tags129_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host129 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number129_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host129 = -9257343388029344640283110832896000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host129 symm Erdos23Certificate90H8Core.tags129_3 Erdos23Certificate90H8Core.tagOK129_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host129 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number129_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host129 = 301458589225200228851987171986759680 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host129 Erdos23Certificate90H8Core.tags129_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host129 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number129_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host129 = 28409782096822128141884738032005120 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host129 Erdos23Certificate90H8Core.tags129_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host129 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number129_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host129 = -18145339723009872452748600315310080 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host129 Erdos23Certificate90H8Core.tags129_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host129 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number129_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host129 = 25166729782775354663561658781132800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host129 symm Erdos23Certificate90H8Core.tags129_3 Erdos23Certificate90H8Core.tagOK129_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host129 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number129_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host129 = -97019604431227800852742321437081600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host129 symm Erdos23Certificate90H8Core.tags129_3 Erdos23Certificate90H8Core.tagOK129_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host129 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number129_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host129 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host129 = -18413867730549590595377965184716800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost129
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host129 = -263054680291676967837461391575040 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host129).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
