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
import Erdos23Certificate90H8CoreHost290Pairs
import Erdos23Certificate90H8CoreHost290Grams
import Erdos23Certificate90H8WideWindow285
import Erdos23Certificate90H8CoreHost291Pairs
import Erdos23Certificate90H8CoreHost291Grams
import Erdos23Certificate90H8CoreHost292Pairs
import Erdos23Certificate90H8CoreHost292Grams
import Erdos23Certificate90H8CoreHost293Pairs
import Erdos23Certificate90H8CoreHost293Grams
import Erdos23Certificate90H8CoreHost294Pairs
import Erdos23Certificate90H8CoreHost294Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked290 : score (matrix 8 0x4a4873) < 0 := by
  have padded : Erdos23Certificate90H8Core.host290 = matrix 8 0x4a4873 :=
    Erdos23Certificate90H8.padded_eq 0x4a4873 Erdos23Certificate90H8Core.padding290 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host290 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host290 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags290_2, Erdos23Certificate90H8Core.tagOK290_2, Erdos23Certificate90H8Core.tagLabel290_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host290 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags290_3, Erdos23Certificate90H8Core.tagOK290_3, Erdos23Certificate90H8Core.tagLabel290_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host290 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags290_4, Erdos23Certificate90H8Core.tagOK290_4, Erdos23Certificate90H8Core.tagLabel290_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host290 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags290_5, Erdos23Certificate90H8Core.tagOK290_5, Erdos23Certificate90H8Core.tagLabel290_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host290 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags290_6, Erdos23Certificate90H8Core.tagOK290_6, Erdos23Certificate90H8Core.tagLabel290_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host290 = -428641331810563682528256000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host290 tags4 tags5).trans Erdos23Certificate90H8Core.number290_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host290 = 30216131140457687040000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host290 Erdos23Certificate90H8Core.tags290_5 Erdos23Certificate90H8Core.tagOK290_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host290 tags5).trans (hs.trans Erdos23Certificate90H8Core.number290_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host290 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host290 tags6).trans Erdos23Certificate90H8Core.number290_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host290 = 186398413210775366092800000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host290 tags6).trans Erdos23Certificate90H8Core.number290_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host290 = -344212403771664957957120000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host290 tags6).trans Erdos23Certificate90H8Core.number290_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host290 = 821561777350001990184960000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host290 tags6).trans Erdos23Certificate90H8Core.number290_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host290 = 117529985113353164943360000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host290 tags6).trans Erdos23Certificate90H8Core.number290_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host290 = -865452531299223528717883337161728000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host290 tags6).trans Erdos23Certificate90H8Core.number290_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host290 = -178998385243283013703680000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host290 tags6).trans Erdos23Certificate90H8Core.number290_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host290 = -60920262871778217481707538489835520 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host290 Erdos23Certificate90H8Core.tags290_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host290 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number290_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host290 = 18976376430493779953479155093780480 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host290 Erdos23Certificate90H8Core.tags290_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host290 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number290_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host290 = 14007738797792532256475412017971200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host290 symm Erdos23Certificate90H8Core.tags290_2 Erdos23Certificate90H8Core.tagOK290_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host290 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number290_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host290 = -140050724114007885848895492210155520 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host290 Erdos23Certificate90H8Core.tags290_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host290 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number290_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host290 = 151823831543702939638959149874462720 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host290 Erdos23Certificate90H8Core.tags290_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host290 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number290_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host290 = 61870635212276541440965458392524800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host290 symm Erdos23Certificate90H8Core.tags290_3 Erdos23Certificate90H8Core.tagOK290_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host290 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number290_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host290 = 102328918883392346047146723593748480 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host290 Erdos23Certificate90H8Core.tags290_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host290 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number290_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host290 = 1666457339449632097596435883941027840 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host290 Erdos23Certificate90H8Core.tags290_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host290 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number290_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host290 = 34111127972719186275884052333358080 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host290 Erdos23Certificate90H8Core.tags290_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host290 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number290_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host290 = -256512703858398037182943972430438400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host290 symm Erdos23Certificate90H8Core.tags290_3 Erdos23Certificate90H8Core.tagOK290_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host290 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number290_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host290 = -19616733361446792313588239266611200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host290 symm Erdos23Certificate90H8Core.tags290_3 Erdos23Certificate90H8Core.tagOK290_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host290 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number290_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host290 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host290 = -911140029327926248169101175375136000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost290
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host290 = -262830553694732432709919687031040 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host290).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked291 : score (matrix 8 0x10a4873) < 0 := by
  have padded : Erdos23Certificate90H8Core.host291 = matrix 8 0x10a4873 :=
    Erdos23Certificate90H8.padded_eq 0x10a4873 Erdos23Certificate90H8Core.padding291 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host291 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host291 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags291_2, Erdos23Certificate90H8Core.tagOK291_2, Erdos23Certificate90H8Core.tagLabel291_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host291 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags291_3, Erdos23Certificate90H8Core.tagOK291_3, Erdos23Certificate90H8Core.tagLabel291_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host291 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags291_4, Erdos23Certificate90H8Core.tagOK291_4, Erdos23Certificate90H8Core.tagLabel291_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host291 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags291_5, Erdos23Certificate90H8Core.tagOK291_5, Erdos23Certificate90H8Core.tagLabel291_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host291 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags291_6, Erdos23Certificate90H8Core.tagOK291_6, Erdos23Certificate90H8Core.tagLabel291_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host291 = -220436298073318527535104000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host291 tags4 tags5).trans Erdos23Certificate90H8Core.number291_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host291 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host291 Erdos23Certificate90H8Core.tags291_5 Erdos23Certificate90H8Core.tagOK291_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host291 tags5).trans (hs.trans Erdos23Certificate90H8Core.number291_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host291 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host291 tags6).trans Erdos23Certificate90H8Core.number291_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host291 = 254844731120267313115273546159104000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host291 tags6).trans Erdos23Certificate90H8Core.number291_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host291 = 866120862758691875005440000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host291 tags6).trans Erdos23Certificate90H8Core.number291_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host291 = -169249903390594768896000000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host291 tags6).trans Erdos23Certificate90H8Core.number291_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host291 = 3915547320088446521149440000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host291 tags6).trans Erdos23Certificate90H8Core.number291_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host291 = 8044967311022762885020266565632000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host291 tags6).trans Erdos23Certificate90H8Core.number291_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host291 = -212352760389353640376320000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host291 tags6).trans Erdos23Certificate90H8Core.number291_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host291 = -1134507391178920648924895075354388480 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host291 Erdos23Certificate90H8Core.tags291_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host291 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number291_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host291 = 549017872691841586717535870258042880 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host291 Erdos23Certificate90H8Core.tags291_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host291 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number291_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host291 = 69581609505970471833742779383808000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host291 symm Erdos23Certificate90H8Core.tags291_2 Erdos23Certificate90H8Core.tagOK291_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host291 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number291_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host291 = 10356363928695924848664059147366400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host291 Erdos23Certificate90H8Core.tags291_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host291 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number291_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host291 = 178997777485196861419903221185802240 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host291 Erdos23Certificate90H8Core.tags291_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host291 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number291_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host291 = 152979757030831264117742015720755200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host291 symm Erdos23Certificate90H8Core.tags291_3 Erdos23Certificate90H8Core.tagOK291_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host291 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number291_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host291 = -986673228533956649261842111263559680 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host291 Erdos23Certificate90H8Core.tags291_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host291 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number291_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host291 = -959044134308069934527551867589713920 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host291 Erdos23Certificate90H8Core.tags291_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host291 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number291_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host291 = 7128547945024551143432417675074560 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host291 Erdos23Certificate90H8Core.tags291_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host291 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number291_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host291 = -148553916427221164549480205109094400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host291 symm Erdos23Certificate90H8Core.tags291_3 Erdos23Certificate90H8Core.tagOK291_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host291 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number291_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host291 = -106719859521099698991127529354035200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host291 symm Erdos23Certificate90H8Core.tags291_3 Erdos23Certificate90H8Core.tagOK291_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host291 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number291_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host291 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host291 = -2075345241501718200635970983495769600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost291
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host291 = -262923458264101462097596070976000 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host291).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked292 : score (matrix 8 0x1b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host292 = matrix 8 0x1b3 :=
    Erdos23Certificate90H8.padded_eq 0x1b3 Erdos23Certificate90H8Core.padding292 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host292 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host292 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags292_2, Erdos23Certificate90H8Core.tagOK292_2, Erdos23Certificate90H8Core.tagLabel292_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host292 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags292_3, Erdos23Certificate90H8Core.tagOK292_3, Erdos23Certificate90H8Core.tagLabel292_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host292 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags292_4, Erdos23Certificate90H8Core.tagOK292_4, Erdos23Certificate90H8Core.tagLabel292_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host292 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags292_5, Erdos23Certificate90H8Core.tagOK292_5, Erdos23Certificate90H8Core.tagLabel292_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host292 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags292_6, Erdos23Certificate90H8Core.tagOK292_6, Erdos23Certificate90H8Core.tagLabel292_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host292 = 1568204465659156762601472000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host292 tags4 tags5).trans Erdos23Certificate90H8Core.number292_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host292 = 12949770488767580160000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host292 Erdos23Certificate90H8Core.tags292_5 Erdos23Certificate90H8Core.tagOK292_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host292 tags5).trans (hs.trans Erdos23Certificate90H8Core.number292_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host292 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host292 tags6).trans Erdos23Certificate90H8Core.number292_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host292 = 1657398803553620049162240000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host292 tags6).trans Erdos23Certificate90H8Core.number292_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host292 = -436893138718971932067840000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host292 tags6).trans Erdos23Certificate90H8Core.number292_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host292 = 1246894003230972034623417083602944000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host292 tags6).trans Erdos23Certificate90H8Core.number292_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host292 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host292 tags6).trans Erdos23Certificate90H8Core.number292_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host292 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host292 tags6).trans Erdos23Certificate90H8Core.number292_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host292 = -1944720104033563633244160000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host292 tags6).trans Erdos23Certificate90H8Core.number292_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host292 = 141476694715249328770242347110809600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host292 Erdos23Certificate90H8Core.tags292_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host292 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number292_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host292 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host292 Erdos23Certificate90H8Core.tags292_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host292 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number292_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host292 = -13902271914163035909266200697241600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host292 symm Erdos23Certificate90H8Core.tags292_2 Erdos23Certificate90H8Core.tagOK292_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host292 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number292_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host292 = 2335965416685564858941653498742599680 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host292 Erdos23Certificate90H8Core.tags292_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host292 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number292_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host292 = -538826763808896621181904552170291200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host292 Erdos23Certificate90H8Core.tags292_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host292 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number292_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host292 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host292 symm Erdos23Certificate90H8Core.tags292_3 Erdos23Certificate90H8Core.tagOK292_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host292 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number292_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host292 = -2444401426884726357435983542598615040 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host292 Erdos23Certificate90H8Core.tags292_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host292 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number292_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host292 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host292 Erdos23Certificate90H8Core.tags292_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host292 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number292_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host292 = 68157575429321910028837088241884160 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host292 Erdos23Certificate90H8Core.tags292_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host292 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number292_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host292 = 622817719094740543820351439545088000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host292 symm Erdos23Certificate90H8Core.tags292_3 Erdos23Certificate90H8Core.tagOK292_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host292 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number292_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host292 = 1938835187781210232268381262191001600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host292 symm Erdos23Certificate90H8Core.tags292_3 Erdos23Certificate90H8Core.tagOK292_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host292 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number292_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host292 = -2938357669058453047633920000000000000 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host292 = -1275861551769221391310923019855699200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost292
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host292 = -263289549392718407402595887520000 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host292).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked293 : score (matrix 8 0x1001b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host293 = matrix 8 0x1001b3 :=
    Erdos23Certificate90H8.padded_eq 0x1001b3 Erdos23Certificate90H8Core.padding293 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host293 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host293 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags293_2, Erdos23Certificate90H8Core.tagOK293_2, Erdos23Certificate90H8Core.tagLabel293_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host293 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags293_3, Erdos23Certificate90H8Core.tagOK293_3, Erdos23Certificate90H8Core.tagLabel293_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host293 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags293_4, Erdos23Certificate90H8Core.tagOK293_4, Erdos23Certificate90H8Core.tagLabel293_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host293 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags293_5, Erdos23Certificate90H8Core.tagOK293_5, Erdos23Certificate90H8Core.tagLabel293_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host293 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags293_6, Erdos23Certificate90H8Core.tagOK293_6, Erdos23Certificate90H8Core.tagLabel293_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host293 = 1901925226555031591553024000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host293 tags4 tags5).trans Erdos23Certificate90H8Core.number293_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host293 = 112231344235985694720000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host293 Erdos23Certificate90H8Core.tags293_5 Erdos23Certificate90H8Core.tagOK293_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host293 tags5).trans (hs.trans Erdos23Certificate90H8Core.number293_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host293 = -1476635571860420303861760000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host293 tags6).trans Erdos23Certificate90H8Core.number293_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host293 = -3139915669377835758555082428868608000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host293 tags6).trans Erdos23Certificate90H8Core.number293_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host293 = -184138626051666339943790748976128000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host293 tags6).trans Erdos23Certificate90H8Core.number293_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host293 = 1998307209137580110968799790486528000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host293 tags6).trans Erdos23Certificate90H8Core.number293_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host293 = -1038116557332782965677591862428672000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host293 tags6).trans Erdos23Certificate90H8Core.number293_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host293 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host293 tags6).trans Erdos23Certificate90H8Core.number293_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host293 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host293 tags6).trans Erdos23Certificate90H8Core.number293_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host293 = 4109498995014722603434385000448000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host293 Erdos23Certificate90H8Core.tags293_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host293 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number293_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host293 = -803938756181868170594438558489210880 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host293 Erdos23Certificate90H8Core.tags293_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host293 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number293_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host293 = -13902271914163035909266200697241600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host293 symm Erdos23Certificate90H8Core.tags293_2 Erdos23Certificate90H8Core.tagOK293_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host293 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number293_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host293 = 1918111823728202777788106448284712960 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host293 Erdos23Certificate90H8Core.tags293_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host293 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number293_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host293 = -205531829554467772059593173342248960 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host293 Erdos23Certificate90H8Core.tags293_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host293 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number293_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host293 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host293 symm Erdos23Certificate90H8Core.tags293_3 Erdos23Certificate90H8Core.tagOK293_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host293 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number293_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host293 = 3208164315541809127433363607618170880 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host293 Erdos23Certificate90H8Core.tags293_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host293 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number293_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host293 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host293 Erdos23Certificate90H8Core.tags293_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host293 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number293_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host293 = -57810526181179493074834746261427200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host293 Erdos23Certificate90H8Core.tags293_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host293 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number293_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host293 = 207073791527086873936488966712934400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host293 symm Erdos23Certificate90H8Core.tags293_3 Erdos23Certificate90H8Core.tagOK293_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host293 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number293_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host293 = -749533908215132217286214165751398400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host293 symm Erdos23Certificate90H8Core.tags293_3 Erdos23Certificate90H8Core.tagOK293_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host293 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number293_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host293 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host293 = -1680662184246985714757306478926956800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost293
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host293 = -262691195790872716661165639097600 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host293).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked294 : score (matrix 8 0x3001b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host294 = matrix 8 0x3001b3 :=
    Erdos23Certificate90H8.padded_eq 0x3001b3 Erdos23Certificate90H8Core.padding294 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host294 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host294 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags294_2, Erdos23Certificate90H8Core.tagOK294_2, Erdos23Certificate90H8Core.tagLabel294_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host294 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags294_3, Erdos23Certificate90H8Core.tagOK294_3, Erdos23Certificate90H8Core.tagLabel294_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host294 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags294_4, Erdos23Certificate90H8Core.tagOK294_4, Erdos23Certificate90H8Core.tagLabel294_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host294 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags294_5, Erdos23Certificate90H8Core.tagOK294_5, Erdos23Certificate90H8Core.tagLabel294_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host294 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags294_6, Erdos23Certificate90H8Core.tagOK294_6, Erdos23Certificate90H8Core.tagLabel294_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host294 = 1074405109697629969932288000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host294 tags4 tags5).trans Erdos23Certificate90H8Core.number294_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host294 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host294 Erdos23Certificate90H8Core.tags294_5 Erdos23Certificate90H8Core.tagOK294_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host294 tags5).trans (hs.trans Erdos23Certificate90H8Core.number294_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host294 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host294 tags6).trans Erdos23Certificate90H8Core.number294_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host294 = 1354247695278615214734636601036800000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host294 tags6).trans Erdos23Certificate90H8Core.number294_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host294 = -823085189701112117621003818715136000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host294 tags6).trans Erdos23Certificate90H8Core.number294_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host294 = -1131837301933062712834243125206016000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host294 tags6).trans Erdos23Certificate90H8Core.number294_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host294 = -1681793391096214075109708613586944000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host294 tags6).trans Erdos23Certificate90H8Core.number294_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host294 = 5394984217780894539264000000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host294 tags6).trans Erdos23Certificate90H8Core.number294_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host294 = -105864391589292292239360000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host294 tags6).trans Erdos23Certificate90H8Core.number294_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host294 = -142237630797864099642126895555399680 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host294 Erdos23Certificate90H8Core.tags294_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host294 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number294_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host294 = -266133348764016059231539999437219840 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host294 Erdos23Certificate90H8Core.tags294_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host294 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number294_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host294 = 40340728943830458395711883893145600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host294 symm Erdos23Certificate90H8Core.tags294_2 Erdos23Certificate90H8Core.tagOK294_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host294 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number294_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host294 = -930015634783106356550840405441986560 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host294 Erdos23Certificate90H8Core.tags294_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host294 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number294_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host294 = 285732360410164222164314224169717760 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host294 Erdos23Certificate90H8Core.tags294_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host294 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number294_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host294 = 100229800561937364942610257858048000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host294 symm Erdos23Certificate90H8Core.tags294_3 Erdos23Certificate90H8Core.tagOK294_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host294 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number294_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host294 = -22065161085784491887771984475832320 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host294 Erdos23Certificate90H8Core.tags294_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host294 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number294_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host294 = -960872025591818472279834619362017280 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host294 Erdos23Certificate90H8Core.tags294_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host294 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number294_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host294 = -14408772009948426748928473264435200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host294 Erdos23Certificate90H8Core.tags294_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host294 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number294_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host294 = 19055971588916221659916234221772800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host294 symm Erdos23Certificate90H8Core.tags294_3 Erdos23Certificate90H8Core.tagOK294_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host294 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number294_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host294 = -989174781797002035050223446556672000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host294 symm Erdos23Certificate90H8Core.tags294_3 Erdos23Certificate90H8Core.tagOK294_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host294 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number294_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host294 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host294 = -1201771184931592258300654011710112000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost294
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host294 = -262929818825406402758192132286720 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host294).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
