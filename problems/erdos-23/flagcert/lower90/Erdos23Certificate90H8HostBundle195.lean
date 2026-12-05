import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreHost195Pairs
import Erdos23Certificate90H8CoreHost195Grams
import Erdos23Certificate90H8WideWindow195
import Erdos23Certificate90H8CoreHost196Pairs
import Erdos23Certificate90H8CoreHost196Grams
import Erdos23Certificate90H8CoreHost197Pairs
import Erdos23Certificate90H8CoreHost197Grams
import Erdos23Certificate90H8CoreHost198Pairs
import Erdos23Certificate90H8CoreHost198Grams
import Erdos23Certificate90H8CoreHost199Pairs
import Erdos23Certificate90H8CoreHost199Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked195 : score (matrix 8 0x8109b13) < 0 := by
  have padded : Erdos23Certificate90H8Core.host195 = matrix 8 0x8109b13 :=
    Erdos23Certificate90H8.padded_eq 0x8109b13 Erdos23Certificate90H8Core.padding195 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host195 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host195 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags195_2, Erdos23Certificate90H8Core.tagOK195_2, Erdos23Certificate90H8Core.tagLabel195_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host195 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags195_3, Erdos23Certificate90H8Core.tagOK195_3, Erdos23Certificate90H8Core.tagLabel195_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host195 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags195_4, Erdos23Certificate90H8Core.tagOK195_4, Erdos23Certificate90H8Core.tagLabel195_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host195 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags195_5, Erdos23Certificate90H8Core.tagOK195_5, Erdos23Certificate90H8Core.tagLabel195_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host195 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags195_6, Erdos23Certificate90H8Core.tagOK195_6, Erdos23Certificate90H8Core.tagLabel195_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host195 = -1720372763841424297887744000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host195 tags4 tags5).trans Erdos23Certificate90H8Core.number195_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host195 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host195 Erdos23Certificate90H8Core.tags195_5 Erdos23Certificate90H8Core.tagOK195_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host195 tags5).trans (hs.trans Erdos23Certificate90H8Core.number195_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host195 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host195 tags6).trans Erdos23Certificate90H8Core.number195_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host195 = -78772134331970343942877122739200000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host195 tags6).trans Erdos23Certificate90H8Core.number195_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host195 = -182602428739956366704640000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host195 tags6).trans Erdos23Certificate90H8Core.number195_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host195 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host195 tags6).trans Erdos23Certificate90H8Core.number195_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host195 = -1441855641013030484398080000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host195 tags6).trans Erdos23Certificate90H8Core.number195_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host195 = 4323360741010512021596160000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host195 tags6).trans Erdos23Certificate90H8Core.number195_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host195 = -55573947263489984324302570002432000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host195 tags6).trans Erdos23Certificate90H8Core.number195_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host195 = 361471830111213352970295661157928960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host195 Erdos23Certificate90H8Core.tags195_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host195 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number195_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host195 = -152102881374846503342318758354544640 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host195 Erdos23Certificate90H8Core.tags195_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host195 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number195_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host195 = 62326933412618711490212470328524800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host195 Erdos23Certificate90H8Core.tags195_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host195 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number195_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host195 = 35778119615146784170471998335754240 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host195 Erdos23Certificate90H8Core.tags195_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host195 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number195_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host195 = -444344673507384567784760321507143680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host195 Erdos23Certificate90H8Core.tags195_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host195 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number195_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host195 = 166796816139751962985421996847513600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host195 Erdos23Certificate90H8Core.tags195_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host195 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number195_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host195 = -172254472798059358387169849220833280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host195 Erdos23Certificate90H8Core.tags195_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host195 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number195_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host195 = -512117261585060140715669581032898560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host195 Erdos23Certificate90H8Core.tags195_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host195 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number195_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host195 = 119776592451835454624707688818360320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host195 Erdos23Certificate90H8Core.tags195_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host195 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number195_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host195 = -34052362775746847195592829965926400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host195 Erdos23Certificate90H8Core.tags195_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host195 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number195_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host195 = 306211835641830383992508395536384000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host195 Erdos23Certificate90H8Core.tags195_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host195 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number195_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host195 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host195 = -581937491549614150095671376195206400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost195
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host195 = -263190397674372949048197993719040 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host195).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked196 : score (matrix 8 0x8509b13) < 0 := by
  have padded : Erdos23Certificate90H8Core.host196 = matrix 8 0x8509b13 :=
    Erdos23Certificate90H8.padded_eq 0x8509b13 Erdos23Certificate90H8Core.padding196 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host196 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host196 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags196_2, Erdos23Certificate90H8Core.tagOK196_2, Erdos23Certificate90H8Core.tagLabel196_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host196 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags196_3, Erdos23Certificate90H8Core.tagOK196_3, Erdos23Certificate90H8Core.tagLabel196_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host196 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags196_4, Erdos23Certificate90H8Core.tagOK196_4, Erdos23Certificate90H8Core.tagLabel196_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host196 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags196_5, Erdos23Certificate90H8Core.tagOK196_5, Erdos23Certificate90H8Core.tagLabel196_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host196 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags196_6, Erdos23Certificate90H8Core.tagOK196_6, Erdos23Certificate90H8Core.tagLabel196_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host196 = -2654776344063259315113984000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host196 tags4 tags5).trans Erdos23Certificate90H8Core.number196_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host196 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host196 Erdos23Certificate90H8Core.tags196_5 Erdos23Certificate90H8Core.tagOK196_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host196 tags5).trans (hs.trans Erdos23Certificate90H8Core.number196_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host196 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host196 tags6).trans Erdos23Certificate90H8Core.number196_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host196 = -156846055354449851177627260861440000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host196 tags6).trans Erdos23Certificate90H8Core.number196_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host196 = -70097873052968354119680000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host196 tags6).trans Erdos23Certificate90H8Core.number196_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host196 = 649070721241162218389290518710784000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host196 tags6).trans Erdos23Certificate90H8Core.number196_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host196 = 659357479790810917079040000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host196 tags6).trans Erdos23Certificate90H8Core.number196_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host196 = 395781494882136351690240000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host196 tags6).trans Erdos23Certificate90H8Core.number196_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host196 = -16677187573035313336320000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host196 tags6).trans Erdos23Certificate90H8Core.number196_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host196 = 380931406140503858885923575020175360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host196 Erdos23Certificate90H8Core.tags196_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host196 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number196_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host196 = -267352879144444201308537613764956160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host196 Erdos23Certificate90H8Core.tags196_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host196 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number196_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host196 = 9877431976109837470215730918195200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host196 Erdos23Certificate90H8Core.tags196_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host196 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number196_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host196 = 52589907472399316470815841029611520 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host196 Erdos23Certificate90H8Core.tags196_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host196 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number196_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host196 = -154319257103915027009640815634309120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host196 Erdos23Certificate90H8Core.tags196_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host196 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number196_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host196 = 33086328609594523485936848433868800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host196 Erdos23Certificate90H8Core.tags196_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host196 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number196_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host196 = 216315499297491077720359839255429120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host196 Erdos23Certificate90H8Core.tags196_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host196 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number196_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host196 = 218292470241007370088537459812782080 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host196 Erdos23Certificate90H8Core.tags196_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host196 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number196_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host196 = -28370029522247756602968241111434240 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host196 Erdos23Certificate90H8Core.tags196_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host196 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number196_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host196 = -47719279769323456324206374204160000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host196 Erdos23Certificate90H8Core.tags196_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host196 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number196_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host196 = 417553266435101701198237296318873600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host196 Erdos23Certificate90H8Core.tags196_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host196 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number196_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host196 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host196 = 363040031723678357674400062653657600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost196
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host196 = -262867773647744839967133422922240 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host196).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked197 : score (matrix 8 0x9109b13) < 0 := by
  have padded : Erdos23Certificate90H8Core.host197 = matrix 8 0x9109b13 :=
    Erdos23Certificate90H8.padded_eq 0x9109b13 Erdos23Certificate90H8Core.padding197 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host197 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host197 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags197_2, Erdos23Certificate90H8Core.tagOK197_2, Erdos23Certificate90H8Core.tagLabel197_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host197 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags197_3, Erdos23Certificate90H8Core.tagOK197_3, Erdos23Certificate90H8Core.tagLabel197_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host197 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags197_4, Erdos23Certificate90H8Core.tagOK197_4, Erdos23Certificate90H8Core.tagLabel197_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host197 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags197_5, Erdos23Certificate90H8Core.tagOK197_5, Erdos23Certificate90H8Core.tagLabel197_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host197 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags197_6, Erdos23Certificate90H8Core.tagOK197_6, Erdos23Certificate90H8Core.tagLabel197_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host197 = -2810731442637813556764672000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host197 tags4 tags5).trans Erdos23Certificate90H8Core.number197_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host197 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host197 Erdos23Certificate90H8Core.tags197_5 Erdos23Certificate90H8Core.tagOK197_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host197 tags5).trans (hs.trans Erdos23Certificate90H8Core.number197_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host197 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host197 tags6).trans Erdos23Certificate90H8Core.number197_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host197 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host197 tags6).trans Erdos23Certificate90H8Core.number197_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host197 = -82615762262841921146880000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host197 tags6).trans Erdos23Certificate90H8Core.number197_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host197 = -477378862973378916802560000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host197 tags6).trans Erdos23Certificate90H8Core.number197_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host197 = 900879342291075589263360000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host197 tags6).trans Erdos23Certificate90H8Core.number197_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host197 = 3476282979689603308431360000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host197 tags6).trans Erdos23Certificate90H8Core.number197_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host197 = -435674269706718561361920000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host197 tags6).trans Erdos23Certificate90H8Core.number197_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host197 = -915295415450520864281825668248576000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host197 Erdos23Certificate90H8Core.tags197_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host197 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number197_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host197 = 1374994649869209753104108834204774400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host197 Erdos23Certificate90H8Core.tags197_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host197 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number197_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host197 = 59747517012126754785735469655654400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host197 Erdos23Certificate90H8Core.tags197_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host197 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number197_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host197 = -217658947773936423244021598491729920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host197 Erdos23Certificate90H8Core.tags197_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host197 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number197_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host197 = -145546425560641157071743882120990720 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host197 Erdos23Certificate90H8Core.tags197_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host197 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number197_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host197 = 128035651511199227682559643486208000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host197 Erdos23Certificate90H8Core.tags197_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host197 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number197_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host197 = -381189935711788744596043312487116800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host197 Erdos23Certificate90H8Core.tags197_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host197 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number197_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host197 = -721154893525450706304958153599590400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host197 Erdos23Certificate90H8Core.tags197_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host197 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number197_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host197 = 159025225441004664881040826552320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host197 Erdos23Certificate90H8Core.tags197_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host197 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number197_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host197 = -156372077396926093927414399930828800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host197 Erdos23Certificate90H8Core.tags197_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host197 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number197_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host197 = 442766391956777904432369826716057600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host197 Erdos23Certificate90H8Core.tags197_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host197 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number197_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host197 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host197 = -39509954260141679310521693927404800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost197
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host197 = -262429704725082448185893916990720 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host197).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked198 : score (matrix 8 0x33) < 0 := by
  have padded : Erdos23Certificate90H8Core.host198 = matrix 8 0x33 :=
    Erdos23Certificate90H8.padded_eq 0x33 Erdos23Certificate90H8Core.padding198 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host198 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host198 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags198_2, Erdos23Certificate90H8Core.tagOK198_2, Erdos23Certificate90H8Core.tagLabel198_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host198 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags198_3, Erdos23Certificate90H8Core.tagOK198_3, Erdos23Certificate90H8Core.tagLabel198_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host198 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags198_4, Erdos23Certificate90H8Core.tagOK198_4, Erdos23Certificate90H8Core.tagLabel198_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host198 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags198_5, Erdos23Certificate90H8Core.tagOK198_5, Erdos23Certificate90H8Core.tagLabel198_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host198 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags198_6, Erdos23Certificate90H8Core.tagOK198_6, Erdos23Certificate90H8Core.tagLabel198_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host198 = -114567252305145371246592000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host198 tags4 tags5).trans Erdos23Certificate90H8Core.number198_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host198 = 397126294988872458240000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host198 Erdos23Certificate90H8Core.tags198_5 Erdos23Certificate90H8Core.tagOK198_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host198 tags5).trans (hs.trans Erdos23Certificate90H8Core.number198_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host198 = 34717458416026314233733120000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host198 tags6).trans Erdos23Certificate90H8Core.number198_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host198 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host198 tags6).trans Erdos23Certificate90H8Core.number198_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host198 = -373858805271956081172480000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host198 tags6).trans Erdos23Certificate90H8Core.number198_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host198 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host198 tags6).trans Erdos23Certificate90H8Core.number198_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host198 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host198 tags6).trans Erdos23Certificate90H8Core.number198_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host198 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host198 tags6).trans Erdos23Certificate90H8Core.number198_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host198 = -5172624280653158556057600000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host198 tags6).trans Erdos23Certificate90H8Core.number198_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host198 = 699981430550735389221969809002905600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host198 Erdos23Certificate90H8Core.tags198_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host198 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number198_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host198 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host198 Erdos23Certificate90H8Core.tags198_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host198 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number198_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host198 = -83903973317454198231812355548774400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host198 Erdos23Certificate90H8Core.tags198_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host198 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number198_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host198 = -6017484990454205804883198669068697600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host198 Erdos23Certificate90H8Core.tags198_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host198 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number198_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host198 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host198 Erdos23Certificate90H8Core.tags198_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host198 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number198_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host198 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host198 Erdos23Certificate90H8Core.tags198_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host198 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number198_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host198 = -15544737661660788389079245412021534720 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host198 Erdos23Certificate90H8Core.tags198_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host198 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number198_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host198 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host198 Erdos23Certificate90H8Core.tags198_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host198 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number198_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host198 = -1588172464055000558837862070595665920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host198 Erdos23Certificate90H8Core.tags198_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host198 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number198_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host198 = 378370944867273563816683634154700800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host198 Erdos23Certificate90H8Core.tags198_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host198 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number198_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host198 = 988631842968322739872324012317081600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host198 Erdos23Certificate90H8Core.tags198_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host198 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number198_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host198 = -5751287234545515385282560000000000000 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host198 = -2535196231827150900359577662035353600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost198
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host198 = -263964688856860266830713795338240 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host198).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked199 : score (matrix 8 0x4033) < 0 := by
  have padded : Erdos23Certificate90H8Core.host199 = matrix 8 0x4033 :=
    Erdos23Certificate90H8.padded_eq 0x4033 Erdos23Certificate90H8Core.padding199 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host199 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host199 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags199_2, Erdos23Certificate90H8Core.tagOK199_2, Erdos23Certificate90H8Core.tagLabel199_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host199 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags199_3, Erdos23Certificate90H8Core.tagOK199_3, Erdos23Certificate90H8Core.tagLabel199_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host199 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags199_4, Erdos23Certificate90H8Core.tagOK199_4, Erdos23Certificate90H8Core.tagLabel199_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host199 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags199_5, Erdos23Certificate90H8Core.tagOK199_5, Erdos23Certificate90H8Core.tagLabel199_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host199 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags199_6, Erdos23Certificate90H8Core.tagOK199_6, Erdos23Certificate90H8Core.tagLabel199_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host199 = 189445931688452744245248000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host199 tags4 tags5).trans Erdos23Certificate90H8Core.number199_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host199 = 293528131078731816960000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host199 Erdos23Certificate90H8Core.tags199_5 Erdos23Certificate90H8Core.tagOK199_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host199 tags5).trans (hs.trans Erdos23Certificate90H8Core.number199_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host199 = -3321005685194011451535360000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host199 tags6).trans Erdos23Certificate90H8Core.number199_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host199 = 17543600888455832748687360000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host199 tags6).trans Erdos23Certificate90H8Core.number199_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host199 = -116238290919235690329673832650752000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host199 tags6).trans Erdos23Certificate90H8Core.number199_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host199 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host199 tags6).trans Erdos23Certificate90H8Core.number199_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host199 = -471441470275682859526090759452672000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host199 tags6).trans Erdos23Certificate90H8Core.number199_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host199 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host199 tags6).trans Erdos23Certificate90H8Core.number199_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host199 = -1669285749968003754639360000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host199 tags6).trans Erdos23Certificate90H8Core.number199_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host199 = 386399176831602706115919876618240000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host199 Erdos23Certificate90H8Core.tags199_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host199 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number199_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host199 = 16228182075951565802047801651200000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host199 Erdos23Certificate90H8Core.tags199_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host199 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number199_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host199 = -83903973317454198231812355548774400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host199 Erdos23Certificate90H8Core.tags199_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host199 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number199_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host199 = -3571716188005707282944579016889466880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host199 Erdos23Certificate90H8Core.tags199_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host199 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number199_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host199 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host199 Erdos23Certificate90H8Core.tags199_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host199 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number199_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host199 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host199 Erdos23Certificate90H8Core.tags199_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host199 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number199_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host199 = -8440670233190930816828062534475980800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host199 Erdos23Certificate90H8Core.tags199_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host199 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number199_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host199 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host199 Erdos23Certificate90H8Core.tags199_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host199 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number199_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host199 = 137097624193028695647097282111365120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host199 Erdos23Certificate90H8Core.tags199_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host199 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number199_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host199 = 470622026181356185857866560764518400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host199 Erdos23Certificate90H8Core.tags199_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host199 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number199_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host199 = -228974364394702757778611738227507200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host199 Erdos23Certificate90H8Core.tags199_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host199 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number199_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host199 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host199 = -1133949143048308935335385607475481600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost199
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host199 = -263137809081283833396323575311360 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host199).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
