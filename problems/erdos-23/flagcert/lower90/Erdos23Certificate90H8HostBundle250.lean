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
import Erdos23Certificate90H8CoreHost250Pairs
import Erdos23Certificate90H8CoreHost250Grams
import Erdos23Certificate90H8WideWindow240
import Erdos23Certificate90H8CoreHost251Pairs
import Erdos23Certificate90H8CoreHost251Grams
import Erdos23Certificate90H8CoreHost252Pairs
import Erdos23Certificate90H8CoreHost252Grams
import Erdos23Certificate90H8CoreHost253Pairs
import Erdos23Certificate90H8CoreHost253Grams
import Erdos23Certificate90H8CoreHost254Pairs
import Erdos23Certificate90H8CoreHost254Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked250 : score (matrix 8 0x4082073) < 0 := by
  have padded : Erdos23Certificate90H8Core.host250 = matrix 8 0x4082073 :=
    Erdos23Certificate90H8.padded_eq 0x4082073 Erdos23Certificate90H8Core.padding250 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host250 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host250 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags250_2, Erdos23Certificate90H8Core.tagOK250_2, Erdos23Certificate90H8Core.tagLabel250_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host250 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags250_3, Erdos23Certificate90H8Core.tagOK250_3, Erdos23Certificate90H8Core.tagLabel250_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host250 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags250_4, Erdos23Certificate90H8Core.tagOK250_4, Erdos23Certificate90H8Core.tagLabel250_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host250 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags250_5, Erdos23Certificate90H8Core.tagOK250_5, Erdos23Certificate90H8Core.tagLabel250_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host250 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags250_6, Erdos23Certificate90H8Core.tagOK250_6, Erdos23Certificate90H8Core.tagLabel250_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host250 = 744673376043132682696704000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host250 tags4 tags5).trans Erdos23Certificate90H8Core.number250_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host250 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host250 Erdos23Certificate90H8Core.tags250_5 Erdos23Certificate90H8Core.tagOK250_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host250 tags5).trans (hs.trans Erdos23Certificate90H8Core.number250_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host250 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host250 tags6).trans Erdos23Certificate90H8Core.number250_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host250 = -760390784871034041994245516029952000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host250 tags6).trans Erdos23Certificate90H8Core.number250_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host250 = 673762181634265071048393727254528000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host250 tags6).trans Erdos23Certificate90H8Core.number250_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host250 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host250 tags6).trans Erdos23Certificate90H8Core.number250_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host250 = 3069355803344016863846400000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host250 tags6).trans Erdos23Certificate90H8Core.number250_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host250 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host250 tags6).trans Erdos23Certificate90H8Core.number250_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host250 = -74598972817904825183766725529600000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host250 tags6).trans Erdos23Certificate90H8Core.number250_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host250 = -418394063953313469470192122080092160 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host250 Erdos23Certificate90H8Core.tags250_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host250 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number250_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host250 = 40818501593853701621156208291409920 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host250 Erdos23Certificate90H8Core.tags250_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host250 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number250_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host250 = -9961951616426373039092766140006400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host250 symm Erdos23Certificate90H8Core.tags250_2 Erdos23Certificate90H8Core.tagOK250_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host250 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number250_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host250 = -1862505054224188436781884778202275840 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host250 Erdos23Certificate90H8Core.tags250_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host250 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number250_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host250 = -321302076180371505108942936235376640 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host250 Erdos23Certificate90H8Core.tags250_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host250 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number250_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host250 = -36024240024990993987081768096460800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host250 symm Erdos23Certificate90H8Core.tags250_3 Erdos23Certificate90H8Core.tagOK250_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host250 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number250_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host250 = -589150719747005545137423792167239680 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host250 Erdos23Certificate90H8Core.tags250_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host250 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number250_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host250 = 249959801187368082020311819358699520 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host250 Erdos23Certificate90H8Core.tags250_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host250 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number250_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host250 = -109149923623057980475334966348298240 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host250 Erdos23Certificate90H8Core.tags250_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host250 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number250_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host250 = 22563559953786462719888952681062400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host250 symm Erdos23Certificate90H8Core.tags250_3 Erdos23Certificate90H8Core.tagOK250_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host250 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number250_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host250 = -173623102142585358913434574317158400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host250 symm Erdos23Certificate90H8Core.tags250_3 Erdos23Certificate90H8Core.tagOK250_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host250 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number250_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host250 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host250 = -446295220065333881592392730681100800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost250
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host250 = -262885509789547730937968241861120 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host250).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked251 : score (matrix 8 0x8082073) < 0 := by
  have padded : Erdos23Certificate90H8Core.host251 = matrix 8 0x8082073 :=
    Erdos23Certificate90H8.padded_eq 0x8082073 Erdos23Certificate90H8Core.padding251 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host251 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host251 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags251_2, Erdos23Certificate90H8Core.tagOK251_2, Erdos23Certificate90H8Core.tagLabel251_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host251 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags251_3, Erdos23Certificate90H8Core.tagOK251_3, Erdos23Certificate90H8Core.tagLabel251_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host251 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags251_4, Erdos23Certificate90H8Core.tagOK251_4, Erdos23Certificate90H8Core.tagLabel251_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host251 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags251_5, Erdos23Certificate90H8Core.tagOK251_5, Erdos23Certificate90H8Core.tagLabel251_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host251 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags251_6, Erdos23Certificate90H8Core.tagOK251_6, Erdos23Certificate90H8Core.tagLabel251_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host251 = -171645810059525193520128000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host251 tags4 tags5).trans Erdos23Certificate90H8Core.number251_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host251 = 47482491792147793920000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host251 Erdos23Certificate90H8Core.tags251_5 Erdos23Certificate90H8Core.tagOK251_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host251 tags5).trans (hs.trans Erdos23Certificate90H8Core.number251_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host251 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host251 tags6).trans Erdos23Certificate90H8Core.number251_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host251 = 366433034932963631205721644249600000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host251 tags6).trans Erdos23Certificate90H8Core.number251_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host251 = -1619571257007434450345683069157376000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host251 tags6).trans Erdos23Certificate90H8Core.number251_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host251 = 236949864746832676454400000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host251 tags6).trans Erdos23Certificate90H8Core.number251_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host251 = -878454261704892261963472019573760000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host251 tags6).trans Erdos23Certificate90H8Core.number251_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host251 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host251 tags6).trans Erdos23Certificate90H8Core.number251_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host251 = -336958687924033926825187255296000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host251 tags6).trans Erdos23Certificate90H8Core.number251_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host251 = -116972177877725013306782135479111680 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host251 Erdos23Certificate90H8Core.tags251_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host251 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number251_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host251 = 73223306187346990095484847552778240 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host251 Erdos23Certificate90H8Core.tags251_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host251 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number251_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host251 = -8374373086793182460114331053260800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host251 symm Erdos23Certificate90H8Core.tags251_2 Erdos23Certificate90H8Core.tagOK251_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host251 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number251_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host251 = -20850931852144856818637731023974400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host251 Erdos23Certificate90H8Core.tags251_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host251 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number251_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host251 = 221731613768056918032961908865044480 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host251 Erdos23Certificate90H8Core.tags251_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host251 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number251_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host251 = 22859305932603715020141393448396800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host251 symm Erdos23Certificate90H8Core.tags251_3 Erdos23Certificate90H8Core.tagOK251_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host251 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number251_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host251 = 788851098140215646922073859562209280 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host251 Erdos23Certificate90H8Core.tags251_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host251 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number251_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host251 = 1063769990218688931309265098190786560 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host251 Erdos23Certificate90H8Core.tags251_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host251 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number251_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host251 = 33907641027931229674863946228208640 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host251 Erdos23Certificate90H8Core.tags251_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host251 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number251_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host251 = 46273736824144676968471565757696000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host251 symm Erdos23Certificate90H8Core.tags251_3 Erdos23Certificate90H8Core.tagOK251_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host251 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number251_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host251 = 4039968875992178174899191978393600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host251 symm Erdos23Certificate90H8Core.tags251_3 Erdos23Certificate90H8Core.tagOK251_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host251 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number251_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host251 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host251 = 178341686452538270376151068261907200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost251
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host251 = -68963760613086227085570017488462080 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host251).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked252 : score (matrix 8 0x4073) < 0 := by
  have padded : Erdos23Certificate90H8Core.host252 = matrix 8 0x4073 :=
    Erdos23Certificate90H8.padded_eq 0x4073 Erdos23Certificate90H8Core.padding252 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host252 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host252 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags252_2, Erdos23Certificate90H8Core.tagOK252_2, Erdos23Certificate90H8Core.tagLabel252_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host252 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags252_3, Erdos23Certificate90H8Core.tagOK252_3, Erdos23Certificate90H8Core.tagLabel252_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host252 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags252_4, Erdos23Certificate90H8Core.tagOK252_4, Erdos23Certificate90H8Core.tagLabel252_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host252 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags252_5, Erdos23Certificate90H8Core.tagOK252_5, Erdos23Certificate90H8Core.tagLabel252_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host252 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags252_6, Erdos23Certificate90H8Core.tagOK252_6, Erdos23Certificate90H8Core.tagLabel252_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host252 = 822061523258666013109248000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host252 tags4 tags5).trans Erdos23Certificate90H8Core.number252_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host252 = 120864524561830748160000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host252 Erdos23Certificate90H8Core.tags252_5 Erdos23Certificate90H8Core.tagOK252_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host252 tags5).trans (hs.trans Erdos23Certificate90H8Core.number252_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host252 = -1568569207228713014814720000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host252 tags6).trans Erdos23Certificate90H8Core.number252_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host252 = 278103236587134755005440000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host252 tags6).trans Erdos23Certificate90H8Core.number252_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host252 = 531900238292649154324413704687616000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host252 tags6).trans Erdos23Certificate90H8Core.number252_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host252 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host252 tags6).trans Erdos23Certificate90H8Core.number252_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host252 = -113843624314273440491520000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host252 tags6).trans Erdos23Certificate90H8Core.number252_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host252 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host252 tags6).trans Erdos23Certificate90H8Core.number252_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host252 = -1662709275844934330280960000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host252 tags6).trans Erdos23Certificate90H8Core.number252_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host252 = 6015811014151879607098013173616640 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host252 Erdos23Certificate90H8Core.tags252_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host252 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number252_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host252 = -12242648738794019650845972579532800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host252 Erdos23Certificate90H8Core.tags252_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host252 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number252_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host252 = -47147390723480385862057055993856000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host252 symm Erdos23Certificate90H8Core.tags252_2 Erdos23Certificate90H8Core.tagOK252_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host252 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number252_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host252 = 725307280354208559082491993400750080 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host252 Erdos23Certificate90H8Core.tags252_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host252 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number252_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host252 = 68609494591714829512751019362611200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host252 Erdos23Certificate90H8Core.tags252_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host252 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number252_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host252 = -65076991094789111384623542823372800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host252 symm Erdos23Certificate90H8Core.tags252_3 Erdos23Certificate90H8Core.tagOK252_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host252 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number252_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host252 = -63987659773104940112193711676047360 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host252 Erdos23Certificate90H8Core.tags252_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host252 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number252_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host252 = -43404223344959711744841701721415680 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host252 Erdos23Certificate90H8Core.tags252_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host252 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number252_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host252 = 309649500667632014638397330919874560 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host252 Erdos23Certificate90H8Core.tags252_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host252 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number252_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host252 = 324714181462801846877236392163123200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host252 symm Erdos23Certificate90H8Core.tags252_3 Erdos23Certificate90H8Core.tagOK252_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host252 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number252_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host252 = 251376295476046568889472506947174400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host252 symm Erdos23Certificate90H8Core.tags252_3 Erdos23Certificate90H8Core.tagOK252_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host252 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number252_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host252 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host252 = 138115733884891868517158002465440000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost252
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host252 = -263200911320716618055021674018560 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host252).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked253 : score (matrix 8 0x84073) < 0 := by
  have padded : Erdos23Certificate90H8Core.host253 = matrix 8 0x84073 :=
    Erdos23Certificate90H8.padded_eq 0x84073 Erdos23Certificate90H8Core.padding253 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host253 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host253 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags253_2, Erdos23Certificate90H8Core.tagOK253_2, Erdos23Certificate90H8Core.tagLabel253_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host253 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags253_3, Erdos23Certificate90H8Core.tagOK253_3, Erdos23Certificate90H8Core.tagLabel253_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host253 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags253_4, Erdos23Certificate90H8Core.tagOK253_4, Erdos23Certificate90H8Core.tagLabel253_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host253 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags253_5, Erdos23Certificate90H8Core.tagOK253_5, Erdos23Certificate90H8Core.tagLabel253_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host253 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags253_6, Erdos23Certificate90H8Core.tagOK253_6, Erdos23Certificate90H8Core.tagLabel253_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host253 = 1130440261208958057093120000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host253 tags4 tags5).trans Erdos23Certificate90H8Core.number253_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host253 = 38849311466302740480000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host253 Erdos23Certificate90H8Core.tags253_5 Erdos23Certificate90H8Core.tagOK253_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host253 tags5).trans (hs.trans Erdos23Certificate90H8Core.number253_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host253 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host253 tags6).trans Erdos23Certificate90H8Core.number253_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host253 = -905526049391969471262720000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host253 tags6).trans Erdos23Certificate90H8Core.number253_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host253 = 891047759926490859008798098315776000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host253 tags6).trans Erdos23Certificate90H8Core.number253_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host253 = -900601620944056000865280000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host253 tags6).trans Erdos23Certificate90H8Core.number253_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host253 = -287851108469851830435840000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host253 tags6).trans Erdos23Certificate90H8Core.number253_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host253 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host253 tags6).trans Erdos23Certificate90H8Core.number253_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host253 = 578524149332327831592960000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host253 tags6).trans Erdos23Certificate90H8Core.number253_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host253 = 35462860745544968571663084331683840 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host253 Erdos23Certificate90H8Core.tags253_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host253 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number253_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host253 = 408403836895102373235493502088744960 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host253 Erdos23Certificate90H8Core.tags253_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host253 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number253_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host253 = 15673403398135404197506465544601600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host253 symm Erdos23Certificate90H8Core.tags253_2 Erdos23Certificate90H8Core.tagOK253_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host253 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number253_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host253 = 39365150595095012531090863721656320 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host253 Erdos23Certificate90H8Core.tags253_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host253 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number253_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host253 = 91596240384415563777273369701560320 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host253 Erdos23Certificate90H8Core.tags253_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host253 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number253_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host253 = -13168469561860905319066840948224000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host253 symm Erdos23Certificate90H8Core.tags253_3 Erdos23Certificate90H8Core.tagOK253_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host253 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number253_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host253 = -351774887730444834360202828730695680 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host253 Erdos23Certificate90H8Core.tags253_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host253 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number253_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host253 = -1355658575596738192848679730380800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host253 Erdos23Certificate90H8Core.tags253_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host253 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number253_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host253 = 22990171820357339856532480845112320 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host253 Erdos23Certificate90H8Core.tags253_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host253 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number253_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host253 = -125823209493339145847557113286809600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host253 symm Erdos23Certificate90H8Core.tags253_3 Erdos23Certificate90H8Core.tagOK253_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host253 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number253_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host253 = 105648761466142409078959167347097600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host253 symm Erdos23Certificate90H8Core.tags253_3 Erdos23Certificate90H8Core.tagOK253_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host253 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number253_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host253 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host253 = -772164047985052745583767950438464000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost253
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host253 = -263144913299112443886381238341120 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host253).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked254 : score (matrix 8 0x2084073) < 0 := by
  have padded : Erdos23Certificate90H8Core.host254 = matrix 8 0x2084073 :=
    Erdos23Certificate90H8.padded_eq 0x2084073 Erdos23Certificate90H8Core.padding254 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host254 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host254 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags254_2, Erdos23Certificate90H8Core.tagOK254_2, Erdos23Certificate90H8Core.tagLabel254_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host254 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags254_3, Erdos23Certificate90H8Core.tagOK254_3, Erdos23Certificate90H8Core.tagLabel254_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host254 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags254_4, Erdos23Certificate90H8Core.tagOK254_4, Erdos23Certificate90H8Core.tagLabel254_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host254 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags254_5, Erdos23Certificate90H8Core.tagOK254_5, Erdos23Certificate90H8Core.tagLabel254_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host254 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags254_6, Erdos23Certificate90H8Core.tagOK254_6, Erdos23Certificate90H8Core.tagLabel254_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host254 = 1335505818040546929638400000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host254 tags4 tags5).trans Erdos23Certificate90H8Core.number254_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host254 = 21582950814612633600000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host254 Erdos23Certificate90H8Core.tags254_5 Erdos23Certificate90H8Core.tagOK254_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host254 tags5).trans (hs.trans Erdos23Certificate90H8Core.number254_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host254 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host254 tags6).trans Erdos23Certificate90H8Core.number254_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host254 = 104602282597181620088735814411264000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host254 tags6).trans Erdos23Certificate90H8Core.number254_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host254 = 701999254112462008518142853374464000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host254 tags6).trans Erdos23Certificate90H8Core.number254_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host254 = -2346342474375474057584640000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host254 tags6).trans Erdos23Certificate90H8Core.number254_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host254 = -522022452466735169832960000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host254 tags6).trans Erdos23Certificate90H8Core.number254_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host254 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host254 tags6).trans Erdos23Certificate90H8Core.number254_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host254 = 740461127434261705866240000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host254 tags6).trans Erdos23Certificate90H8Core.number254_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host254 = 134126915248301281448927081730048000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host254 Erdos23Certificate90H8Core.tags254_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host254 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number254_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host254 = -417116282231272409768543291919175680 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host254 Erdos23Certificate90H8Core.tags254_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host254 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number254_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host254 = -30159492760071529694936429779353600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host254 symm Erdos23Certificate90H8Core.tags254_2 Erdos23Certificate90H8Core.tagOK254_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host254 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number254_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host254 = 104725488627943252564178684406067200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host254 Erdos23Certificate90H8Core.tags254_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host254 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number254_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host254 = 94593169369574853352624638066585600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host254 Erdos23Certificate90H8Core.tags254_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host254 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number254_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host254 = 16845863691217843837211627261491200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host254 symm Erdos23Certificate90H8Core.tags254_3 Erdos23Certificate90H8Core.tagOK254_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host254 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number254_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host254 = 402511771636992366724853585016053760 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host254 Erdos23Certificate90H8Core.tags254_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host254 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number254_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host254 = 906750958968581120333042586921123840 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host254 Erdos23Certificate90H8Core.tags254_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host254 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number254_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host254 = 63015896740448621767386276034744320 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host254 Erdos23Certificate90H8Core.tags254_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host254 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number254_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host254 = -361508106862347601146230482544332800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host254 symm Erdos23Certificate90H8Core.tags254_3 Erdos23Certificate90H8Core.tagOK254_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host254 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number254_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host254 = -149466707873654980835813849137152000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host254 symm Erdos23Certificate90H8Core.tags254_3 Erdos23Certificate90H8Core.tagOK254_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host254 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number254_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host254 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host254 = -800369019686815467143929986706732800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost254
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host254 = -263038974246978267310892864904960 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host254).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
