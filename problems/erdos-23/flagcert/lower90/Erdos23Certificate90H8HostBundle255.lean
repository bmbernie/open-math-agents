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
import Erdos23Certificate90H8CoreHost255Pairs
import Erdos23Certificate90H8CoreHost255Grams
import Erdos23Certificate90H8WideWindow255
import Erdos23Certificate90H8CoreHost256Pairs
import Erdos23Certificate90H8CoreHost256Grams
import Erdos23Certificate90H8CoreHost257Pairs
import Erdos23Certificate90H8CoreHost257Grams
import Erdos23Certificate90H8CoreHost258Pairs
import Erdos23Certificate90H8CoreHost258Grams
import Erdos23Certificate90H8CoreHost259Pairs
import Erdos23Certificate90H8CoreHost259Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked255 : score (matrix 8 0x4084073) < 0 := by
  have padded : Erdos23Certificate90H8Core.host255 = matrix 8 0x4084073 :=
    Erdos23Certificate90H8.padded_eq 0x4084073 Erdos23Certificate90H8Core.padding255 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host255 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host255 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags255_2, Erdos23Certificate90H8Core.tagOK255_2, Erdos23Certificate90H8Core.tagLabel255_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host255 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags255_3, Erdos23Certificate90H8Core.tagOK255_3, Erdos23Certificate90H8Core.tagLabel255_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host255 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags255_4, Erdos23Certificate90H8Core.tagOK255_4, Erdos23Certificate90H8Core.tagLabel255_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host255 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags255_5, Erdos23Certificate90H8Core.tagOK255_5, Erdos23Certificate90H8Core.tagLabel255_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host255 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags255_6, Erdos23Certificate90H8Core.tagOK255_6, Erdos23Certificate90H8Core.tagLabel255_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host255 = 554179176445912907129856000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host255 tags4 tags5).trans Erdos23Certificate90H8Core.number255_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host255 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host255 Erdos23Certificate90H8Core.tags255_5 Erdos23Certificate90H8Core.tagOK255_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host255 tags5).trans (hs.trans Erdos23Certificate90H8Core.number255_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host255 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host255 tags6).trans Erdos23Certificate90H8Core.number255_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host255 = 781080834011115760657920000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host255 tags6).trans Erdos23Certificate90H8Core.number255_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host255 = 385470282624707441784118305858048000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host255 tags6).trans Erdos23Certificate90H8Core.number255_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host255 = -884252205360281990453760000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host255 tags6).trans Erdos23Certificate90H8Core.number255_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host255 = 1317268439338065466134780261923328000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host255 tags6).trans Erdos23Certificate90H8Core.number255_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host255 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host255 tags6).trans Erdos23Certificate90H8Core.number255_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host255 = -52876721327412772441694359037952000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host255 tags6).trans Erdos23Certificate90H8Core.number255_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host255 = -80149926892319745213492345666170880 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host255 Erdos23Certificate90H8Core.tags255_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host255 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number255_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host255 = -93961299842947920475668283123046400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host255 Erdos23Certificate90H8Core.tags255_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host255 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number255_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host255 = -8431978551056179702784639985254400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host255 symm Erdos23Certificate90H8Core.tags255_2 Erdos23Certificate90H8Core.tagOK255_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host255 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number255_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host255 = -16924832373342299556229034313093120 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host255 Erdos23Certificate90H8Core.tags255_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host255 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number255_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host255 = 22558217596037338240528006233354240 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host255 Erdos23Certificate90H8Core.tags255_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host255 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number255_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host255 = 11425111694444606614184000463206400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host255 symm Erdos23Certificate90H8Core.tags255_3 Erdos23Certificate90H8Core.tagOK255_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host255 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number255_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host255 = -1318114686411309302336588234590126080 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host255 Erdos23Certificate90H8Core.tags255_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host255 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number255_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host255 = -848459241221504975597284501569269760 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host255 Erdos23Certificate90H8Core.tags255_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host255 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number255_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host255 = 2579414393348254265007715732193280 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host255 Erdos23Certificate90H8Core.tags255_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host255 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number255_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host255 = 19023801576171099874683842010470400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host255 symm Erdos23Certificate90H8Core.tags255_3 Erdos23Certificate90H8Core.tagOK255_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host255 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number255_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host255 = -60794610722862090091248252439756800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host255 symm Erdos23Certificate90H8Core.tags255_3 Erdos23Certificate90H8Core.tagOK255_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host255 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number255_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host255 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host255 = 270117220388444443675832841921081600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost255
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host255 = -263004634789957491838676582987520 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host255).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked256 : score (matrix 8 0x104073) < 0 := by
  have padded : Erdos23Certificate90H8Core.host256 = matrix 8 0x104073 :=
    Erdos23Certificate90H8.padded_eq 0x104073 Erdos23Certificate90H8Core.padding256 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host256 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host256 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags256_2, Erdos23Certificate90H8Core.tagOK256_2, Erdos23Certificate90H8Core.tagLabel256_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host256 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags256_3, Erdos23Certificate90H8Core.tagOK256_3, Erdos23Certificate90H8Core.tagLabel256_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host256 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags256_4, Erdos23Certificate90H8Core.tagOK256_4, Erdos23Certificate90H8Core.tagLabel256_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host256 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags256_5, Erdos23Certificate90H8Core.tagOK256_5, Erdos23Certificate90H8Core.tagLabel256_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host256 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags256_6, Erdos23Certificate90H8Core.tagOK256_6, Erdos23Certificate90H8Core.tagLabel256_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host256 = 990761657662048122031104000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host256 tags4 tags5).trans Erdos23Certificate90H8Core.number256_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host256 = 56115672117992847360000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host256 Erdos23Certificate90H8Core.tags256_5 Erdos23Certificate90H8Core.tagOK256_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host256 tags5).trans (hs.trans Erdos23Certificate90H8Core.number256_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host256 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host256 tags6).trans Erdos23Certificate90H8Core.number256_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host256 = -1769781398116195573401600000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host256 tags6).trans Erdos23Certificate90H8Core.number256_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host256 = 611077656190357826159500678855680000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host256 tags6).trans Erdos23Certificate90H8Core.number256_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host256 = -148939914983723396628480000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host256 tags6).trans Erdos23Certificate90H8Core.number256_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host256 = -236036307162428477424899738076672000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host256 tags6).trans Erdos23Certificate90H8Core.number256_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host256 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host256 tags6).trans Erdos23Certificate90H8Core.number256_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host256 = -644416556010151858053120000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host256 tags6).trans Erdos23Certificate90H8Core.number256_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host256 = -19432944855485844953817344821309440 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host256 Erdos23Certificate90H8Core.tags256_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host256 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number256_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host256 = -6611905843677038200932355444623360 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host256 Erdos23Certificate90H8Core.tags256_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host256 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number256_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host256 = -71126778842309182552603176281702400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host256 symm Erdos23Certificate90H8Core.tags256_2 Erdos23Certificate90H8Core.tagOK256_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host256 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number256_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host256 = 911764328647242083397287627626721280 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host256 Erdos23Certificate90H8Core.tags256_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host256 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number256_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host256 = 78440619866315477828548435513282560 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host256 Erdos23Certificate90H8Core.tags256_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host256 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number256_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host256 = -61605274050555797466846453022156800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host256 symm Erdos23Certificate90H8Core.tags256_3 Erdos23Certificate90H8Core.tagOK256_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host256 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number256_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host256 = 91636283044609974565929416287825920 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host256 Erdos23Certificate90H8Core.tags256_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host256 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number256_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host256 = -206665144083322840371049192300584960 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host256 Erdos23Certificate90H8Core.tags256_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host256 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number256_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host256 = 45259714515783183984716741812961280 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host256 Erdos23Certificate90H8Core.tags256_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host256 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number256_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host256 = 91489331256907245272230159295078400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host256 symm Erdos23Certificate90H8Core.tags256_3 Erdos23Certificate90H8Core.tagOK256_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host256 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number256_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host256 = 127603905170543590964368022529638400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host256 symm Erdos23Certificate90H8Core.tags256_3 Erdos23Certificate90H8Core.tagOK256_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host256 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number256_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host256 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host256 = 160204141077006636599043854235744000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost256
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host256 = -262914399043020890619323790117120 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host256).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked257 : score (matrix 8 0x4104073) < 0 := by
  have padded : Erdos23Certificate90H8Core.host257 = matrix 8 0x4104073 :=
    Erdos23Certificate90H8.padded_eq 0x4104073 Erdos23Certificate90H8Core.padding257 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host257 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host257 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags257_2, Erdos23Certificate90H8Core.tagOK257_2, Erdos23Certificate90H8Core.tagLabel257_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host257 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags257_3, Erdos23Certificate90H8Core.tagOK257_3, Erdos23Certificate90H8Core.tagLabel257_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host257 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags257_4, Erdos23Certificate90H8Core.tagOK257_4, Erdos23Certificate90H8Core.tagLabel257_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host257 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags257_5, Erdos23Certificate90H8Core.tagOK257_5, Erdos23Certificate90H8Core.tagLabel257_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host257 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags257_6, Erdos23Certificate90H8Core.tagOK257_6, Erdos23Certificate90H8Core.tagLabel257_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host257 = 362329579808935442694144000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host257 tags4 tags5).trans Erdos23Certificate90H8Core.number257_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host257 = 47482491792147793920000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host257 Erdos23Certificate90H8Core.tags257_5 Erdos23Certificate90H8Core.tagOK257_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host257 tags5).trans (hs.trans Erdos23Certificate90H8Core.number257_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host257 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host257 tags6).trans Erdos23Certificate90H8Core.number257_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host257 = -1243158246478720304221528650175488000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host257 tags6).trans Erdos23Certificate90H8Core.number257_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host257 = -444701323409198018354152617148416000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host257 tags6).trans Erdos23Certificate90H8Core.number257_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host257 = 218896541718502567772160000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host257 tags6).trans Erdos23Certificate90H8Core.number257_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host257 = 1793518892822497382855866420116480000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host257 tags6).trans Erdos23Certificate90H8Core.number257_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host257 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host257 tags6).trans Erdos23Certificate90H8Core.number257_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host257 = -345837522489140591078400000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host257 tags6).trans Erdos23Certificate90H8Core.number257_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host257 = -13122477368115303366951742168657920 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host257 Erdos23Certificate90H8Core.tags257_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host257 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number257_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host257 = 42301027639061248652206270743490560 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host257 Erdos23Certificate90H8Core.tags257_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host257 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number257_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host257 = -5190604781765374207720017941299200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host257 symm Erdos23Certificate90H8Core.tags257_2 Erdos23Certificate90H8Core.tagOK257_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host257 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number257_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host257 = 442561238681847922391669821483315200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host257 Erdos23Certificate90H8Core.tags257_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host257 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number257_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host257 = 162760659715544611434065758548172800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host257 Erdos23Certificate90H8Core.tags257_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host257 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number257_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host257 = 4034309182198641812794854964838400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host257 symm Erdos23Certificate90H8Core.tags257_3 Erdos23Certificate90H8Core.tagOK257_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host257 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number257_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host257 = -153231353565336928048398693400350720 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host257 Erdos23Certificate90H8Core.tags257_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host257 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number257_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host257 = -268410128730215150307966662152396800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host257 Erdos23Certificate90H8Core.tags257_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host257 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number257_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host257 = -148135269515082738412482237224816640 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host257 Erdos23Certificate90H8Core.tags257_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host257 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number257_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host257 = 14608692967385637394634911612723200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host257 symm Erdos23Certificate90H8Core.tags257_3 Erdos23Certificate90H8Core.tagOK257_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host257 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number257_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host257 = -152447444061302028141148523338137600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host257 symm Erdos23Certificate90H8Core.tags257_3 Erdos23Certificate90H8Core.tagOK257_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host257 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number257_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host257 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host257 = -314521950138249698466305676792307200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost257
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host257 = -262886209004885677512782872849920 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host257).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked258 : score (matrix 8 0x8104073) < 0 := by
  have padded : Erdos23Certificate90H8Core.host258 = matrix 8 0x8104073 :=
    Erdos23Certificate90H8.padded_eq 0x8104073 Erdos23Certificate90H8Core.padding258 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host258 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host258 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags258_2, Erdos23Certificate90H8Core.tagOK258_2, Erdos23Certificate90H8Core.tagLabel258_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host258 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags258_3, Erdos23Certificate90H8Core.tagOK258_3, Erdos23Certificate90H8Core.tagLabel258_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host258 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags258_4, Erdos23Certificate90H8Core.tagOK258_4, Erdos23Certificate90H8Core.tagLabel258_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host258 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags258_5, Erdos23Certificate90H8Core.tagOK258_5, Erdos23Certificate90H8Core.tagLabel258_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host258 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags258_6, Erdos23Certificate90H8Core.tagOK258_6, Erdos23Certificate90H8Core.tagLabel258_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host258 = -495256965467438716996608000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host258 tags4 tags5).trans Erdos23Certificate90H8Core.number258_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host258 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host258 Erdos23Certificate90H8Core.tags258_5 Erdos23Certificate90H8Core.tagOK258_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host258 tags5).trans (hs.trans Erdos23Certificate90H8Core.number258_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host258 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host258 tags6).trans Erdos23Certificate90H8Core.number258_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host258 = -255573396709540419466690116590592000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host258 tags6).trans Erdos23Certificate90H8Core.number258_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host258 = 322591578610506182614148322134016000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host258 tags6).trans Erdos23Certificate90H8Core.number258_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host258 = -127501593887581392568320000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host258 tags6).trans Erdos23Certificate90H8Core.number258_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host258 = 543332953561719893671477469887488000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host258 tags6).trans Erdos23Certificate90H8Core.number258_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host258 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host258 tags6).trans Erdos23Certificate90H8Core.number258_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host258 = -34300084463487969283667111196672000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host258 tags6).trans Erdos23Certificate90H8Core.number258_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host258 = -98277396260329682078734032393646080 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host258 Erdos23Certificate90H8Core.tags258_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host258 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number258_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host258 = -477472345738268311239572240703959040 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host258 Erdos23Certificate90H8Core.tags258_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host258 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number258_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host258 = -94112609249599327190766960584294400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host258 symm Erdos23Certificate90H8Core.tags258_2 Erdos23Certificate90H8Core.tagOK258_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host258 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number258_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host258 = 59412734621183614970309999767511040 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host258 Erdos23Certificate90H8Core.tags258_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host258 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number258_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host258 = -138061088291678306487070538122137600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host258 Erdos23Certificate90H8Core.tags258_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host258 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number258_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host258 = -80117558750951776214286848860723200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host258 symm Erdos23Certificate90H8Core.tags258_3 Erdos23Certificate90H8Core.tagOK258_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host258 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number258_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host258 = -146314095269633750424584789185720320 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host258 Erdos23Certificate90H8Core.tags258_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host258 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number258_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host258 = -66727557610233024532775153340211200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host258 Erdos23Certificate90H8Core.tags258_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host258 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number258_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host258 = -61751228582596139910535561908894720 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host258 Erdos23Certificate90H8Core.tags258_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host258 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number258_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host258 = 102133288493202761959890485310566400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host258 symm Erdos23Certificate90H8Core.tags258_3 Erdos23Certificate90H8Core.tagOK258_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host258 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number258_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host258 = 84341528052414217205589513525657600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host258 symm Erdos23Certificate90H8Core.tags258_3 Erdos23Certificate90H8Core.tagOK258_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host258 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number258_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host258 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host258 = 963390685776684156382562925619219200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost258
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host258 = -263151165627989589632636642392320 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host258).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked259 : score (matrix 8 0x4873) < 0 := by
  have padded : Erdos23Certificate90H8Core.host259 = matrix 8 0x4873 :=
    Erdos23Certificate90H8.padded_eq 0x4873 Erdos23Certificate90H8Core.padding259 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host259 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host259 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags259_2, Erdos23Certificate90H8Core.tagOK259_2, Erdos23Certificate90H8Core.tagLabel259_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host259 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags259_3, Erdos23Certificate90H8Core.tagOK259_3, Erdos23Certificate90H8Core.tagLabel259_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host259 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags259_4, Erdos23Certificate90H8Core.tagOK259_4, Erdos23Certificate90H8Core.tagLabel259_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host259 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags259_5, Erdos23Certificate90H8Core.tagOK259_5, Erdos23Certificate90H8Core.tagLabel259_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host259 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags259_6, Erdos23Certificate90H8Core.tagOK259_6, Erdos23Certificate90H8Core.tagLabel259_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host259 = 1439615327149750228144128000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host259 tags4 tags5).trans Erdos23Certificate90H8Core.number259_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host259 = 112231344235985694720000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host259 Erdos23Certificate90H8Core.tags259_5 Erdos23Certificate90H8Core.tagOK259_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host259 tags5).trans (hs.trans Erdos23Certificate90H8Core.number259_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host259 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host259 tags6).trans Erdos23Certificate90H8Core.number259_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host259 = 4392413724702783062384640000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host259 tags6).trans Erdos23Certificate90H8Core.number259_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host259 = -183344345687275636469760000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host259 tags6).trans Erdos23Certificate90H8Core.number259_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host259 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host259 tags6).trans Erdos23Certificate90H8Core.number259_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host259 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host259 tags6).trans Erdos23Certificate90H8Core.number259_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host259 = -424022797684017427230720000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host259 tags6).trans Erdos23Certificate90H8Core.number259_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host259 = -1177167579185252282664960000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host259 tags6).trans Erdos23Certificate90H8Core.number259_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host259 = -231383751755649704456516718673121280 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host259 Erdos23Certificate90H8Core.tags259_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host259 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number259_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host259 = -48814717983856109983926652518420480 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host259 Erdos23Certificate90H8Core.tags259_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host259 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number259_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host259 = -44781155391777667680317446324224000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host259 symm Erdos23Certificate90H8Core.tags259_2 Erdos23Certificate90H8Core.tagOK259_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host259 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number259_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host259 = -1275468476166360316802342763500912640 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host259 Erdos23Certificate90H8Core.tags259_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host259 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number259_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host259 = 201043062841358274443992161739407360 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host259 Erdos23Certificate90H8Core.tags259_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host259 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number259_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host259 = -112683379938273428128744019626598400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host259 symm Erdos23Certificate90H8Core.tags259_3 Erdos23Certificate90H8Core.tagOK259_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host259 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number259_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host259 = -1538344718058466104273288285080002560 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host259 Erdos23Certificate90H8Core.tags259_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host259 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number259_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host259 = -992718680566753519231791250407997440 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host259 Erdos23Certificate90H8Core.tags259_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host259 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number259_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host259 = 74289610179660548939369158227701760 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host259 Erdos23Certificate90H8Core.tags259_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host259 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number259_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host259 = 358014550537639561639686200430796800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host259 symm Erdos23Certificate90H8Core.tags259_3 Erdos23Certificate90H8Core.tagOK259_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host259 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number259_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host259 = 378207076196386041996393173090304000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host259 symm Erdos23Certificate90H8Core.tags259_3 Erdos23Certificate90H8Core.tagOK259_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host259 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number259_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host259 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host259 = -927348273569034039376851365355264000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost259
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host259 = -263180143152824031009807998330880 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host259).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
