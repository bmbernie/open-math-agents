import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreHost100Pairs
import Erdos23Certificate90H8CoreHost100Grams
import Erdos23Certificate90H8WideWindow090
import Erdos23Certificate90H8CoreHost101Pairs
import Erdos23Certificate90H8CoreHost101Grams
import Erdos23Certificate90H8CoreHost102Pairs
import Erdos23Certificate90H8CoreHost102Grams
import Erdos23Certificate90H8CoreHost103Pairs
import Erdos23Certificate90H8CoreHost103Grams
import Erdos23Certificate90H8CoreHost104Pairs
import Erdos23Certificate90H8CoreHost104Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked100 : score (matrix 8 0x2466113) < 0 := by
  have padded : Erdos23Certificate90H8Core.host100 = matrix 8 0x2466113 :=
    Erdos23Certificate90H8.padded_eq 0x2466113 Erdos23Certificate90H8Core.padding100 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host100 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host100 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags100_2, Erdos23Certificate90H8Core.tagOK100_2, Erdos23Certificate90H8Core.tagLabel100_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host100 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags100_3, Erdos23Certificate90H8Core.tagOK100_3, Erdos23Certificate90H8Core.tagLabel100_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host100 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags100_4, Erdos23Certificate90H8Core.tagOK100_4, Erdos23Certificate90H8Core.tagLabel100_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host100 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags100_5, Erdos23Certificate90H8Core.tagOK100_5, Erdos23Certificate90H8Core.tagLabel100_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host100 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags100_6, Erdos23Certificate90H8Core.tagOK100_6, Erdos23Certificate90H8Core.tagLabel100_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host100 = -879683668219907109199872000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host100 tags4 tags5).trans Erdos23Certificate90H8Core.number100_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host100 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host100 Erdos23Certificate90H8Core.tags100_5 Erdos23Certificate90H8Core.tagOK100_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host100 tags5).trans (hs.trans Erdos23Certificate90H8Core.number100_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host100 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host100 tags6).trans Erdos23Certificate90H8Core.number100_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host100 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host100 tags6).trans Erdos23Certificate90H8Core.number100_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host100 = 372659317871622140620800000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host100 tags6).trans Erdos23Certificate90H8Core.number100_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host100 = 3543710415478445175828480000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host100 tags6).trans Erdos23Certificate90H8Core.number100_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host100 = -460864067344199991521280000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host100 tags6).trans Erdos23Certificate90H8Core.number100_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host100 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host100 tags6).trans Erdos23Certificate90H8Core.number100_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host100 = -595917735601632970014720000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host100 tags6).trans Erdos23Certificate90H8Core.number100_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host100 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host100 Erdos23Certificate90H8Core.tags100_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host100 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number100_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host100 = 326093788163867837274386719227740160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host100 Erdos23Certificate90H8Core.tags100_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host100 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number100_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host100 = -9611714610163606316412875695718400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host100 Erdos23Certificate90H8Core.tags100_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host100 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number100_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host100 = -222400107150714188709538471745863680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host100 Erdos23Certificate90H8Core.tags100_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host100 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number100_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host100 = 841218901132258566287452221814456320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host100 Erdos23Certificate90H8Core.tags100_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host100 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number100_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host100 = -24162158710801812136051999453593600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host100 Erdos23Certificate90H8Core.tags100_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host100 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number100_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host100 = -1545861678531643575668594184050442240 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host100 Erdos23Certificate90H8Core.tags100_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host100 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number100_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host100 = 391617474831113568318678153413099520 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host100 Erdos23Certificate90H8Core.tags100_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host100 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number100_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host100 = 61866776613585482334409281630842880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host100 Erdos23Certificate90H8Core.tags100_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host100 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number100_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host100 = -212781500981395970971698838597017600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host100 Erdos23Certificate90H8Core.tags100_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host100 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number100_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host100 = 156970010950074746863980596291174400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host100 Erdos23Certificate90H8Core.tags100_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host100 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number100_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host100 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host100 = -1743116676355999146569383565335987200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost100
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host100 = -262622465490853579364962501309440 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host100).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked101 : score (matrix 8 0x4036113) < 0 := by
  have padded : Erdos23Certificate90H8Core.host101 = matrix 8 0x4036113 :=
    Erdos23Certificate90H8.padded_eq 0x4036113 Erdos23Certificate90H8Core.padding101 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host101 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host101 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags101_2, Erdos23Certificate90H8Core.tagOK101_2, Erdos23Certificate90H8Core.tagLabel101_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host101 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags101_3, Erdos23Certificate90H8Core.tagOK101_3, Erdos23Certificate90H8Core.tagLabel101_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host101 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags101_4, Erdos23Certificate90H8Core.tagOK101_4, Erdos23Certificate90H8Core.tagLabel101_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host101 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags101_5, Erdos23Certificate90H8Core.tagOK101_5, Erdos23Certificate90H8Core.tagLabel101_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host101 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags101_6, Erdos23Certificate90H8Core.tagOK101_6, Erdos23Certificate90H8Core.tagLabel101_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host101 = -322875051285026717503488000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host101 tags4 tags5).trans Erdos23Certificate90H8Core.number101_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host101 = 38849311466302740480000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host101 Erdos23Certificate90H8Core.tags101_5 Erdos23Certificate90H8Core.tagOK101_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host101 tags5).trans (hs.trans Erdos23Certificate90H8Core.number101_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host101 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host101 tags6).trans Erdos23Certificate90H8Core.number101_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host101 = 424974052193235910041600000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host101 tags6).trans Erdos23Certificate90H8Core.number101_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host101 = -337754832491230211199953017202688000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host101 tags6).trans Erdos23Certificate90H8Core.number101_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host101 = 1338202569474969306071040000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host101 tags6).trans Erdos23Certificate90H8Core.number101_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host101 = 732256170963376223193281055175680000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host101 tags6).trans Erdos23Certificate90H8Core.number101_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host101 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host101 tags6).trans Erdos23Certificate90H8Core.number101_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host101 = -435900887403289855303680000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host101 tags6).trans Erdos23Certificate90H8Core.number101_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host101 = 327638625694355302449245807282565120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host101 Erdos23Certificate90H8Core.tags101_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host101 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number101_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host101 = -703973593656191436962696084162396160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host101 Erdos23Certificate90H8Core.tags101_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host101 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number101_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host101 = -1704428340858276014229273988300800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host101 Erdos23Certificate90H8Core.tags101_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host101 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number101_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host101 = -1062225660693110334045746335413534720 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host101 Erdos23Certificate90H8Core.tags101_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host101 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number101_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host101 = 212420316736989439832331589049364480 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host101 Erdos23Certificate90H8Core.tags101_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host101 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number101_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host101 = 54445625052854302734441509703168000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host101 Erdos23Certificate90H8Core.tags101_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host101 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number101_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host101 = -28777201101715993210672676152381440 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host101 Erdos23Certificate90H8Core.tags101_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host101 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number101_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host101 = 571676157235274001720133262584504320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host101 Erdos23Certificate90H8Core.tags101_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host101 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number101_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host101 = -36809219425171969460176457129472000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host101 Erdos23Certificate90H8Core.tags101_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host101 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number101_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host101 = 21946329251057883240079460451532800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host101 Erdos23Certificate90H8Core.tags101_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host101 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number101_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host101 = -170346270972069483873838270208409600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host101 Erdos23Certificate90H8Core.tags101_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host101 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number101_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host101 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host101 = -622304958820065773080108202902425600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost101
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host101 = -262946120314940892435632912793600 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host101).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked102 : score (matrix 8 0x4236113) < 0 := by
  have padded : Erdos23Certificate90H8Core.host102 = matrix 8 0x4236113 :=
    Erdos23Certificate90H8.padded_eq 0x4236113 Erdos23Certificate90H8Core.padding102 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host102 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host102 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags102_2, Erdos23Certificate90H8Core.tagOK102_2, Erdos23Certificate90H8Core.tagLabel102_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host102 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags102_3, Erdos23Certificate90H8Core.tagOK102_3, Erdos23Certificate90H8Core.tagLabel102_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host102 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags102_4, Erdos23Certificate90H8Core.tagOK102_4, Erdos23Certificate90H8Core.tagLabel102_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host102 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags102_5, Erdos23Certificate90H8Core.tagOK102_5, Erdos23Certificate90H8Core.tagLabel102_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host102 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags102_6, Erdos23Certificate90H8Core.tagOK102_6, Erdos23Certificate90H8Core.tagLabel102_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host102 = -1437675234840148424085504000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host102 tags4 tags5).trans Erdos23Certificate90H8Core.number102_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host102 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host102 Erdos23Certificate90H8Core.tags102_5 Erdos23Certificate90H8Core.tagOK102_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host102 tags5).trans (hs.trans Erdos23Certificate90H8Core.number102_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host102 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host102 tags6).trans Erdos23Certificate90H8Core.number102_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host102 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host102 tags6).trans Erdos23Certificate90H8Core.number102_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host102 = 127014296437673096094720000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host102 tags6).trans Erdos23Certificate90H8Core.number102_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host102 = 390403110487638600253440000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host102 tags6).trans Erdos23Certificate90H8Core.number102_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host102 = 675192134014985507880960000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host102 tags6).trans Erdos23Certificate90H8Core.number102_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host102 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host102 tags6).trans Erdos23Certificate90H8Core.number102_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host102 = -486126693862314047262720000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host102 tags6).trans Erdos23Certificate90H8Core.number102_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host102 = -27875978822960392050047787155804160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host102 Erdos23Certificate90H8Core.tags102_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host102 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number102_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host102 = 941423623976331547551904777133967360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host102 Erdos23Certificate90H8Core.tags102_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host102 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number102_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host102 = -8605971039102966441230815390924800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host102 Erdos23Certificate90H8Core.tags102_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host102 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number102_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host102 = -335947098354652098045677080836771840 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host102 Erdos23Certificate90H8Core.tags102_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host102 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number102_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host102 = -283379865267229747034455072029757440 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host102 Erdos23Certificate90H8Core.tags102_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host102 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number102_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host102 = 33849007686618983796884404372992000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host102 Erdos23Certificate90H8Core.tags102_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host102 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number102_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host102 = -279744655356719865458146923608125440 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host102 Erdos23Certificate90H8Core.tags102_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host102 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number102_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host102 = 107717425196892754068171930268016640 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host102 Erdos23Certificate90H8Core.tags102_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host102 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number102_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host102 = 25922436602652091941099686348252160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host102 Erdos23Certificate90H8Core.tags102_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host102 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number102_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host102 = 115118718828564514288015442863411200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host102 Erdos23Certificate90H8Core.tags102_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host102 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number102_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host102 = 136520141801180585478311161449676800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host102 Erdos23Certificate90H8Core.tags102_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host102 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number102_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host102 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host102 = 305931964927104122800848731033126400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost102
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host102 = -262637583485736223425545551941120 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host102).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked103 : score (matrix 8 0x4436113) < 0 := by
  have padded : Erdos23Certificate90H8Core.host103 = matrix 8 0x4436113 :=
    Erdos23Certificate90H8.padded_eq 0x4436113 Erdos23Certificate90H8Core.padding103 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host103 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host103 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags103_2, Erdos23Certificate90H8Core.tagOK103_2, Erdos23Certificate90H8Core.tagLabel103_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host103 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags103_3, Erdos23Certificate90H8Core.tagOK103_3, Erdos23Certificate90H8Core.tagLabel103_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host103 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags103_4, Erdos23Certificate90H8Core.tagOK103_4, Erdos23Certificate90H8Core.tagLabel103_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host103 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags103_5, Erdos23Certificate90H8Core.tagOK103_5, Erdos23Certificate90H8Core.tagLabel103_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host103 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags103_6, Erdos23Certificate90H8Core.tagOK103_6, Erdos23Certificate90H8Core.tagLabel103_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host103 = -650033797680087862745088000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host103 tags4 tags5).trans Erdos23Certificate90H8Core.number103_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host103 = 30216131140457687040000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host103 Erdos23Certificate90H8Core.tags103_5 Erdos23Certificate90H8Core.tagOK103_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host103 tags5).trans (hs.trans Erdos23Certificate90H8Core.number103_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host103 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host103 tags6).trans Erdos23Certificate90H8Core.number103_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host103 = 186398413210775366092800000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host103 tags6).trans Erdos23Certificate90H8Core.number103_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host103 = -55584045713559056071648735922688000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host103 tags6).trans Erdos23Certificate90H8Core.number103_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host103 = 880908597675914059929600000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host103 tags6).trans Erdos23Certificate90H8Core.number103_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host103 = 53244666647267310673920000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host103 tags6).trans Erdos23Certificate90H8Core.number103_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host103 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host103 tags6).trans Erdos23Certificate90H8Core.number103_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host103 = -559019844700174887321600000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host103 tags6).trans Erdos23Certificate90H8Core.number103_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host103 = 28363563513324836702508653026099200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host103 Erdos23Certificate90H8Core.tags103_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host103 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number103_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host103 = -454019269764346512168246531880181760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host103 Erdos23Certificate90H8Core.tags103_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host103 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number103_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host103 = -31519345100283505433101987794124800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host103 Erdos23Certificate90H8Core.tags103_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host103 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number103_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host103 = 156318039994211126918529566468751360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host103 Erdos23Certificate90H8Core.tags103_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host103 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number103_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host103 = 95429540872990450324624489592094720 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host103 Erdos23Certificate90H8Core.tags103_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host103 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number103_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host103 = -62660252907234722849202961143091200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host103 Erdos23Certificate90H8Core.tags103_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host103 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number103_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host103 = -889005655649626157052829702249021440 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host103 Erdos23Certificate90H8Core.tags103_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host103 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number103_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host103 = -223472350579558221981645317097062400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host103 Erdos23Certificate90H8Core.tags103_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host103 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number103_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host103 = 213613523321652634967596886952099840 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host103 Erdos23Certificate90H8Core.tags103_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host103 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number103_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host103 = 556467211407229745148982705774694400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host103 Erdos23Certificate90H8Core.tags103_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host103 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number103_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host103 = -19904165011270718351071507729612800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host103 Erdos23Certificate90H8Core.tags103_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host103 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number103_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host103 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host103 = 743996034131879343621762978324825600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost103
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host103 = -263005190439082554109463677217280 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host103).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked104 : score (matrix 8 0x8236113) < 0 := by
  have padded : Erdos23Certificate90H8Core.host104 = matrix 8 0x8236113 :=
    Erdos23Certificate90H8.padded_eq 0x8236113 Erdos23Certificate90H8Core.padding104 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host104 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host104 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags104_2, Erdos23Certificate90H8Core.tagOK104_2, Erdos23Certificate90H8Core.tagLabel104_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host104 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags104_3, Erdos23Certificate90H8Core.tagOK104_3, Erdos23Certificate90H8Core.tagLabel104_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host104 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags104_4, Erdos23Certificate90H8Core.tagOK104_4, Erdos23Certificate90H8Core.tagLabel104_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host104 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags104_5, Erdos23Certificate90H8Core.tagOK104_5, Erdos23Certificate90H8Core.tagLabel104_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host104 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags104_6, Erdos23Certificate90H8Core.tagOK104_6, Erdos23Certificate90H8Core.tagLabel104_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host104 = -2439200498777523220303872000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host104 tags4 tags5).trans Erdos23Certificate90H8Core.number104_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host104 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host104 Erdos23Certificate90H8Core.tags104_5 Erdos23Certificate90H8Core.tagOK104_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host104 tags5).trans (hs.trans Erdos23Certificate90H8Core.number104_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host104 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host104 tags6).trans Erdos23Certificate90H8Core.number104_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host104 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host104 tags6).trans Erdos23Certificate90H8Core.number104_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host104 = 212848193354803760687491667450880000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host104 tags6).trans Erdos23Certificate90H8Core.number104_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host104 = -192420565551519540884501125819392000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host104 tags6).trans Erdos23Certificate90H8Core.number104_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host104 = -2003571745907343279769300969921536000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host104 tags6).trans Erdos23Certificate90H8Core.number104_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host104 = 5398995278884426941173760000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host104 tags6).trans Erdos23Certificate90H8Core.number104_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host104 = -435480025966800309411840000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host104 tags6).trans Erdos23Certificate90H8Core.number104_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host104 = -826069701212789236307760782628311040 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host104 Erdos23Certificate90H8Core.tags104_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host104 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number104_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host104 = -35521150264581364525455860248289280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host104 Erdos23Certificate90H8Core.tags104_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host104 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number104_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host104 = -16678906279395063561491371986124800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host104 Erdos23Certificate90H8Core.tags104_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host104 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number104_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host104 = 868223519534300315628330925023559680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host104 Erdos23Certificate90H8Core.tags104_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host104 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number104_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host104 = 179392739524473678233559472942817280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host104 Erdos23Certificate90H8Core.tags104_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host104 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number104_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host104 = 40581303732704942575658556315033600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host104 Erdos23Certificate90H8Core.tags104_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host104 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number104_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host104 = 131654930903783442565184388013424640 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host104 Erdos23Certificate90H8Core.tags104_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host104 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number104_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host104 = -534518893562035657511064852461813760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host104 Erdos23Certificate90H8Core.tags104_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host104 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number104_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host104 = 734628485397961114048066472524800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host104 Erdos23Certificate90H8Core.tags104_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host104 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number104_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host104 = -50371279912757274818302594040371200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host104 Erdos23Certificate90H8Core.tags104_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host104 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number104_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host104 = 415461260957304341577830211757670400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host104 Erdos23Certificate90H8Core.tags104_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host104 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number104_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host104 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host104 = -714321533073916392743098017447379200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost104
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host104 = -262445131465956280824286577306880 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host104).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
