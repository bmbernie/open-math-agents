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
import Erdos23Certificate90H8CoreHost265Pairs
import Erdos23Certificate90H8CoreHost265Grams
import Erdos23Certificate90H8WideWindow255
import Erdos23Certificate90H8CoreHost266Pairs
import Erdos23Certificate90H8CoreHost266Grams
import Erdos23Certificate90H8CoreHost267Pairs
import Erdos23Certificate90H8CoreHost267Grams
import Erdos23Certificate90H8CoreHost268Pairs
import Erdos23Certificate90H8CoreHost268Grams
import Erdos23Certificate90H8CoreHost269Pairs
import Erdos23Certificate90H8CoreHost269Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked265 : score (matrix 8 0x100c873) < 0 := by
  have padded : Erdos23Certificate90H8Core.host265 = matrix 8 0x100c873 :=
    Erdos23Certificate90H8.padded_eq 0x100c873 Erdos23Certificate90H8Core.padding265 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host265 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host265 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags265_2, Erdos23Certificate90H8Core.tagOK265_2, Erdos23Certificate90H8Core.tagLabel265_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host265 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags265_3, Erdos23Certificate90H8Core.tagOK265_3, Erdos23Certificate90H8Core.tagLabel265_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host265 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags265_4, Erdos23Certificate90H8Core.tagOK265_4, Erdos23Certificate90H8Core.tagLabel265_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host265 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags265_5, Erdos23Certificate90H8Core.tagOK265_5, Erdos23Certificate90H8Core.tagLabel265_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host265 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags265_6, Erdos23Certificate90H8Core.tagOK265_6, Erdos23Certificate90H8Core.tagLabel265_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host265 = 189924405000025232452608000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host265 tags4 tags5).trans Erdos23Certificate90H8Core.number265_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host265 = 38849311466302740480000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host265 Erdos23Certificate90H8Core.tags265_5 Erdos23Certificate90H8Core.tagOK265_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host265 tags5).trans (hs.trans Erdos23Certificate90H8Core.number265_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host265 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host265 tags6).trans Erdos23Certificate90H8Core.number265_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host265 = 1109034153163867257169920000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host265 tags6).trans Erdos23Certificate90H8Core.number265_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host265 = -148260112607448226344960000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host265 tags6).trans Erdos23Certificate90H8Core.number265_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host265 = 507517859130079307811840000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host265 tags6).trans Erdos23Certificate90H8Core.number265_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host265 = -186937209688126356264960000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host265 tags6).trans Erdos23Certificate90H8Core.number265_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host265 = -318288466664505773468379355954176000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host265 tags6).trans Erdos23Certificate90H8Core.number265_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host265 = -160707145077355743899338982151168000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host265 tags6).trans Erdos23Certificate90H8Core.number265_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host265 = -12905844882983866598729577497948160 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host265 Erdos23Certificate90H8Core.tags265_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host265 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number265_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host265 = 479941566213336074359868865773214720 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host265 Erdos23Certificate90H8Core.tags265_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host265 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number265_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host265 = 13475302549079108194941489886003200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host265 symm Erdos23Certificate90H8Core.tags265_2 Erdos23Certificate90H8Core.tagOK265_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host265 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number265_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host265 = -57597099885917801578259614464491520 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host265 Erdos23Certificate90H8Core.tags265_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host265 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number265_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host265 = -156745641263407945298172724471265280 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host265 Erdos23Certificate90H8Core.tags265_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host265 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number265_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host265 = -57658205976184507650850097451878400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host265 symm Erdos23Certificate90H8Core.tags265_3 Erdos23Certificate90H8Core.tagOK265_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host265 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number265_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host265 = -553823285540918472900460680734453760 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host265 Erdos23Certificate90H8Core.tags265_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host265 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number265_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host265 = 177916667197551488968508430086430720 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host265 Erdos23Certificate90H8Core.tags265_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host265 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number265_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host265 = 43864682297837444192435648618403840 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host265 Erdos23Certificate90H8Core.tags265_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host265 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number265_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host265 = -88716756625344024939635504524185600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host265 symm Erdos23Certificate90H8Core.tags265_3 Erdos23Certificate90H8Core.tagOK265_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host265 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number265_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host265 = -88329888499405620719815391821824000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host265 symm Erdos23Certificate90H8Core.tags265_3 Erdos23Certificate90H8Core.tagOK265_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host265 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number265_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host265 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host265 = -730817151055007518660252436810899200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost265
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host265 = -262860748527204693691931518237440 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host265).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked266 : score (matrix 8 0x800c873) < 0 := by
  have padded : Erdos23Certificate90H8Core.host266 = matrix 8 0x800c873 :=
    Erdos23Certificate90H8.padded_eq 0x800c873 Erdos23Certificate90H8Core.padding266 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host266 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host266 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags266_2, Erdos23Certificate90H8Core.tagOK266_2, Erdos23Certificate90H8Core.tagLabel266_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host266 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags266_3, Erdos23Certificate90H8Core.tagOK266_3, Erdos23Certificate90H8Core.tagLabel266_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host266 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags266_4, Erdos23Certificate90H8Core.tagOK266_4, Erdos23Certificate90H8Core.tagLabel266_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host266 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags266_5, Erdos23Certificate90H8Core.tagOK266_5, Erdos23Certificate90H8Core.tagLabel266_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host266 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags266_6, Erdos23Certificate90H8Core.tagOK266_6, Erdos23Certificate90H8Core.tagLabel266_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host266 = -41709160543994390329344000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host266 tags4 tags5).trans Erdos23Certificate90H8Core.number266_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host266 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host266 Erdos23Certificate90H8Core.tags266_5 Erdos23Certificate90H8Core.tagOK266_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host266 tags5).trans (hs.trans Erdos23Certificate90H8Core.number266_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host266 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host266 tags6).trans Erdos23Certificate90H8Core.number266_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host266 = -265332910905559195776000000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host266 tags6).trans Erdos23Certificate90H8Core.number266_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host266 = -234720146047864565975040000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host266 tags6).trans Erdos23Certificate90H8Core.number266_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host266 = 1056103307579129033255001336672768000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host266 tags6).trans Erdos23Certificate90H8Core.number266_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host266 = 1164478399701303959838720000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host266 tags6).trans Erdos23Certificate90H8Core.number266_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host266 = 498517521669514384050870187398144000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host266 tags6).trans Erdos23Certificate90H8Core.number266_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host266 = -2814273141339476300434153555968000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host266 tags6).trans Erdos23Certificate90H8Core.number266_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host266 = -128235906277402481499385615712808960 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host266 Erdos23Certificate90H8Core.tags266_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host266 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number266_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host266 = -94996746680891416308960393888460800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host266 Erdos23Certificate90H8Core.tags266_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host266 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number266_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host266 = -56236690386195996512637669998592000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host266 symm Erdos23Certificate90H8Core.tags266_2 Erdos23Certificate90H8Core.tagOK266_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host266 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number266_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host266 = -182283399145732315474977203454750720 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host266 Erdos23Certificate90H8Core.tags266_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host266 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number266_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host266 = -266610134032580835159124677867294720 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host266 Erdos23Certificate90H8Core.tags266_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host266 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number266_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host266 = -221026970728884061786114886086656000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host266 symm Erdos23Certificate90H8Core.tags266_3 Erdos23Certificate90H8Core.tagOK266_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host266 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number266_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host266 = 132879084573653871813699425032826880 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host266 Erdos23Certificate90H8Core.tags266_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host266 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number266_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host266 = -278681015118600212746048267075891200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host266 Erdos23Certificate90H8Core.tags266_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host266 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number266_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host266 = -35875234452980711866475353806090240 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host266 Erdos23Certificate90H8Core.tags266_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host266 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number266_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host266 = 96922534114778171759633502259200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host266 symm Erdos23Certificate90H8Core.tags266_3 Erdos23Certificate90H8Core.tagOK266_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host266 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number266_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host266 = -517861668304450010253380635518566400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host266 symm Erdos23Certificate90H8Core.tags266_3 Erdos23Certificate90H8Core.tagOK266_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host266 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number266_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host266 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host266 = -525953720558168524406318781937536000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost266
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host266 = -262740266928167264191056296616960 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host266).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked267 : score (matrix 8 0x840c873) < 0 := by
  have padded : Erdos23Certificate90H8Core.host267 = matrix 8 0x840c873 :=
    Erdos23Certificate90H8.padded_eq 0x840c873 Erdos23Certificate90H8Core.padding267 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host267 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host267 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags267_2, Erdos23Certificate90H8Core.tagOK267_2, Erdos23Certificate90H8Core.tagLabel267_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host267 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags267_3, Erdos23Certificate90H8Core.tagOK267_3, Erdos23Certificate90H8Core.tagLabel267_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host267 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags267_4, Erdos23Certificate90H8Core.tagOK267_4, Erdos23Certificate90H8Core.tagLabel267_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host267 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags267_5, Erdos23Certificate90H8Core.tagOK267_5, Erdos23Certificate90H8Core.tagLabel267_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host267 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags267_6, Erdos23Certificate90H8Core.tagOK267_6, Erdos23Certificate90H8Core.tagLabel267_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host267 = -303436032253848566747136000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host267 tags4 tags5).trans Erdos23Certificate90H8Core.number267_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host267 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host267 Erdos23Certificate90H8Core.tags267_5 Erdos23Certificate90H8Core.tagOK267_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host267 tags5).trans (hs.trans Erdos23Certificate90H8Core.number267_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host267 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host267 tags6).trans Erdos23Certificate90H8Core.number267_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host267 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host267 tags6).trans Erdos23Certificate90H8Core.number267_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host267 = 558988976807433210931200000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host267 tags6).trans Erdos23Certificate90H8Core.number267_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host267 = 1030689120202144293702348406324224000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host267 tags6).trans Erdos23Certificate90H8Core.number267_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host267 = -275455992738547890339840000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host267 tags6).trans Erdos23Certificate90H8Core.number267_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host267 = 1597213283976073886456680885389312000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host267 tags6).trans Erdos23Certificate90H8Core.number267_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host267 = -3010777968732905226240000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host267 tags6).trans Erdos23Certificate90H8Core.number267_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host267 = 4185386877295300483238703421733130240 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host267 Erdos23Certificate90H8Core.tags267_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host267 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number267_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host267 = 105690788237389461042824072587100160 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host267 Erdos23Certificate90H8Core.tags267_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host267 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number267_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host267 = -142961254431784890190125216045465600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host267 symm Erdos23Certificate90H8Core.tags267_2 Erdos23Certificate90H8Core.tagOK267_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host267 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number267_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host267 = -1464137886976335193932396787150725120 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host267 Erdos23Certificate90H8Core.tags267_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host267 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number267_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host267 = -847785456015907497389027577934110720 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host267 Erdos23Certificate90H8Core.tags267_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host267 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number267_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host267 = -458882457676898701855556642335948800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host267 symm Erdos23Certificate90H8Core.tags267_3 Erdos23Certificate90H8Core.tagOK267_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host267 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number267_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host267 = -962748975711713823214757153473904640 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host267 Erdos23Certificate90H8Core.tags267_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host267 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number267_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host267 = -995859485465300211672683709437214720 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host267 Erdos23Certificate90H8Core.tags267_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host267 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number267_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host267 = 24155589859243584621697137729024000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host267 Erdos23Certificate90H8Core.tags267_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host267 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number267_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host267 = -59751727061188684265935007781888000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host267 symm Erdos23Certificate90H8Core.tags267_3 Erdos23Certificate90H8Core.tagOK267_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host267 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number267_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host267 = -619415196578307747135421815737548800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host267 symm Erdos23Certificate90H8Core.tags267_3 Erdos23Certificate90H8Core.tagOK267_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host267 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number267_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host267 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host267 = -1368942359263956067650188778793267200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost267
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host267 = -262965764937259625854764927283200 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host267).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked268 : score (matrix 8 0x24873) < 0 := by
  have padded : Erdos23Certificate90H8Core.host268 = matrix 8 0x24873 :=
    Erdos23Certificate90H8.padded_eq 0x24873 Erdos23Certificate90H8Core.padding268 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host268 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host268 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags268_2, Erdos23Certificate90H8Core.tagOK268_2, Erdos23Certificate90H8Core.tagLabel268_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host268 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags268_3, Erdos23Certificate90H8Core.tagOK268_3, Erdos23Certificate90H8Core.tagLabel268_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host268 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags268_4, Erdos23Certificate90H8Core.tagOK268_4, Erdos23Certificate90H8Core.tagLabel268_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host268 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags268_5, Erdos23Certificate90H8Core.tagOK268_5, Erdos23Certificate90H8Core.tagLabel268_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host268 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags268_6, Erdos23Certificate90H8Core.tagOK268_6, Erdos23Certificate90H8Core.tagLabel268_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host268 = 1313639879256999922231296000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host268 tags4 tags5).trans Erdos23Certificate90H8Core.number268_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host268 = 47482491792147793920000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host268 Erdos23Certificate90H8Core.tags268_5 Erdos23Certificate90H8Core.tagOK268_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host268 tags5).trans (hs.trans Erdos23Certificate90H8Core.number268_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host268 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host268 tags6).trans Erdos23Certificate90H8Core.number268_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host268 = 1429409614154517802920960000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host268 tags6).trans Erdos23Certificate90H8Core.number268_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host268 = -132767196424715759280673147656192000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host268 tags6).trans Erdos23Certificate90H8Core.number268_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host268 = -127501593887581392568320000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host268 tags6).trans Erdos23Certificate90H8Core.number268_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host268 = 940034630472431155200000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host268 tags6).trans Erdos23Certificate90H8Core.number268_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host268 = -375368230922976176649888110063616000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host268 tags6).trans Erdos23Certificate90H8Core.number268_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host268 = -243581656431452222822400000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host268 tags6).trans Erdos23Certificate90H8Core.number268_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host268 = -99318272776659011236118900157895680 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host268 Erdos23Certificate90H8Core.tags268_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host268 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number268_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host268 = 124121814237747029625540463499719680 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host268 Erdos23Certificate90H8Core.tags268_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host268 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number268_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host268 = 15197098046946239898579566606745600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host268 symm Erdos23Certificate90H8Core.tags268_2 Erdos23Certificate90H8Core.tagOK268_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host268 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number268_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host268 = -334922131168499348629936916818636800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host268 Erdos23Certificate90H8Core.tags268_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host268 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number268_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host268 = -34781948854805280699764722187366400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host268 Erdos23Certificate90H8Core.tags268_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host268 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number268_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host268 = 41280170338417558707826257933619200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host268 symm Erdos23Certificate90H8Core.tags268_3 Erdos23Certificate90H8Core.tagOK268_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host268 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number268_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host268 = -30158364844397144858995131682775040 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host268 Erdos23Certificate90H8Core.tags268_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host268 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number268_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host268 = -316717873949519420159735311828377600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host268 Erdos23Certificate90H8Core.tags268_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host268 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number268_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host268 = 366049688826851574910724873310720 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host268 Erdos23Certificate90H8Core.tags268_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host268 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number268_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host268 = -35029396658440039702843984706611200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host268 symm Erdos23Certificate90H8Core.tags268_3 Erdos23Certificate90H8Core.tagOK268_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host268 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number268_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host268 = 200984853662354127371069042166988800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host268 symm Erdos23Certificate90H8Core.tags268_3 Erdos23Certificate90H8Core.tagOK268_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host268 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number268_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host268 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host268 = -1443538349441988123298689482573836800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost268
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host268 = -263009552604162501983652594923520 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host268).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked269 : score (matrix 8 0x824873) < 0 := by
  have padded : Erdos23Certificate90H8Core.host269 = matrix 8 0x824873 :=
    Erdos23Certificate90H8.padded_eq 0x824873 Erdos23Certificate90H8Core.padding269 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host269 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host269 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags269_2, Erdos23Certificate90H8Core.tagOK269_2, Erdos23Certificate90H8Core.tagLabel269_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host269 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags269_3, Erdos23Certificate90H8Core.tagOK269_3, Erdos23Certificate90H8Core.tagLabel269_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host269 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags269_4, Erdos23Certificate90H8Core.tagOK269_4, Erdos23Certificate90H8Core.tagLabel269_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host269 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags269_5, Erdos23Certificate90H8Core.tagOK269_5, Erdos23Certificate90H8Core.tagLabel269_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host269 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags269_6, Erdos23Certificate90H8Core.tagOK269_6, Erdos23Certificate90H8Core.tagLabel269_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host269 = 782502935579428341003264000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host269 tags4 tags5).trans Erdos23Certificate90H8Core.number269_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host269 = 38849311466302740480000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host269 Erdos23Certificate90H8Core.tags269_5 Erdos23Certificate90H8Core.tagOK269_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host269 tags5).trans (hs.trans Erdos23Certificate90H8Core.number269_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host269 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host269 tags6).trans Erdos23Certificate90H8Core.number269_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host269 = -122308943247069097790067364592640000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host269 tags6).trans Erdos23Certificate90H8Core.number269_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host269 = -11066465587779227941765218768384000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host269 tags6).trans Erdos23Certificate90H8Core.number269_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host269 = 239887320709350669949440000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host269 tags6).trans Erdos23Certificate90H8Core.number269_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host269 = -111146755957200701337600000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host269 tags6).trans Erdos23Certificate90H8Core.number269_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host269 = -322327535558834966760388182417408000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host269 tags6).trans Erdos23Certificate90H8Core.number269_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host269 = -325269501523476071063040000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host269 tags6).trans Erdos23Certificate90H8Core.number269_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host269 = 255977494582572647738955138993500160 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host269 Erdos23Certificate90H8Core.tags269_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host269 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number269_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host269 = -498239290545503419387540744700313600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host269 Erdos23Certificate90H8Core.tags269_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host269 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number269_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host269 = -7031034190876114848746283776409600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host269 symm Erdos23Certificate90H8Core.tags269_2 Erdos23Certificate90H8Core.tagOK269_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host269 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number269_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host269 = 603407203152105732480091282051031040 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host269 Erdos23Certificate90H8Core.tags269_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host269 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number269_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host269 = 55188488879957516842964286352803840 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host269 Erdos23Certificate90H8Core.tags269_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host269 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number269_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host269 = -2756235664068855405969289124505600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host269 symm Erdos23Certificate90H8Core.tags269_3 Erdos23Certificate90H8Core.tagOK269_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host269 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number269_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host269 = 32156715411482818825141480451727360 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host269 Erdos23Certificate90H8Core.tags269_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host269 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number269_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host269 = 290571368294905458108869211287224320 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host269 Erdos23Certificate90H8Core.tags269_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host269 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number269_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host269 = -72997087400637001618844459720309760 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host269 Erdos23Certificate90H8Core.tags269_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host269 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number269_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host269 = -243400284167191356651104312775475200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host269 symm Erdos23Certificate90H8Core.tags269_3 Erdos23Certificate90H8Core.tagOK269_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host269 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number269_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host269 = -73457523778704948090359207755776000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host269 symm Erdos23Certificate90H8Core.tags269_3 Erdos23Certificate90H8Core.tagOK269_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host269 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number269_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host269 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host269 = -508803076082758636843493637971116800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost269
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host269 = -262895627994472310193302466051840 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host269).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
