import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreHost380Pairs
import Erdos23Certificate90H8CoreHost380Grams
import Erdos23Certificate90H8WideWindow375
import Erdos23Certificate90H8CoreHost381Pairs
import Erdos23Certificate90H8CoreHost381Grams
import Erdos23Certificate90H8CoreHost382Pairs
import Erdos23Certificate90H8CoreHost382Grams
import Erdos23Certificate90H8CoreHost383Pairs
import Erdos23Certificate90H8CoreHost383Grams
import Erdos23Certificate90H8CoreHost384Pairs
import Erdos23Certificate90H8CoreHost384Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked380 : score (matrix 8 0x81825b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host380 = matrix 8 0x81825b3 :=
    Erdos23Certificate90H8.padded_eq 0x81825b3 Erdos23Certificate90H8Core.padding380 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host380 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host380 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags380_2, Erdos23Certificate90H8Core.tagOK380_2, Erdos23Certificate90H8Core.tagLabel380_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host380 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags380_3, Erdos23Certificate90H8Core.tagOK380_3, Erdos23Certificate90H8Core.tagLabel380_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host380 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags380_4, Erdos23Certificate90H8Core.tagOK380_4, Erdos23Certificate90H8Core.tagLabel380_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host380 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags380_5, Erdos23Certificate90H8Core.tagOK380_5, Erdos23Certificate90H8Core.tagLabel380_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host380 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags380_6, Erdos23Certificate90H8Core.tagOK380_6, Erdos23Certificate90H8Core.tagLabel380_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host380 = -2815925075893329807052800000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host380 tags4 tags5).trans Erdos23Certificate90H8Core.number380_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host380 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host380 Erdos23Certificate90H8Core.tags380_5 Erdos23Certificate90H8Core.tagOK380_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host380 tags5).trans (hs.trans Erdos23Certificate90H8Core.number380_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host380 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host380 tags6).trans Erdos23Certificate90H8Core.number380_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host380 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host380 tags6).trans Erdos23Certificate90H8Core.number380_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host380 = -165231524525683842293760000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host380 tags6).trans Erdos23Certificate90H8Core.number380_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host380 = -2463936213847138109667029762546688000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host380 tags6).trans Erdos23Certificate90H8Core.number380_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host380 = 764955367909934829283320856418304000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host380 tags6).trans Erdos23Certificate90H8Core.number380_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host380 = 2512545363636669893790720000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host380 tags6).trans Erdos23Certificate90H8Core.number380_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host380 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host380 tags6).trans Erdos23Certificate90H8Core.number380_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host380 = 803696866828083534188064176479457280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host380 Erdos23Certificate90H8Core.tags380_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host380 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number380_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host380 = -143864956380714084277249020428206080 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host380 Erdos23Certificate90H8Core.tags380_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host380 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number380_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host380 = 136711835245340457545301818248396800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host380 Erdos23Certificate90H8Core.tags380_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host380 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number380_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host380 = -989195684991662100708138828791808000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host380 Erdos23Certificate90H8Core.tags380_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host380 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number380_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host380 = 402520610676317780909132886724853760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host380 Erdos23Certificate90H8Core.tags380_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host380 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number380_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host380 = 209727539556819642394938886208716800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host380 Erdos23Certificate90H8Core.tags380_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host380 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number380_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host380 = -608612645999520545463940711012761600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host380 Erdos23Certificate90H8Core.tags380_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host380 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number380_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host380 = 464707911568511492985005099025776640 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host380 Erdos23Certificate90H8Core.tags380_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host380 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number380_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host380 = -58081321029850478000251807375872000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host380 Erdos23Certificate90H8Core.tags380_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host380 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number380_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host380 = -82834226400283430002492991656550400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host380 Erdos23Certificate90H8Core.tags380_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host380 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number380_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host380 = 403097323821118221020589407777587200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host380 Erdos23Certificate90H8Core.tags380_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host380 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number380_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host380 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host380 = 1629456246377302782242640982294195200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost380
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host380 = -262583448083763105949008634598400 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host380).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked381 : score (matrix 8 0x83825b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host381 = matrix 8 0x83825b3 :=
    Erdos23Certificate90H8.padded_eq 0x83825b3 Erdos23Certificate90H8Core.padding381 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host381 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host381 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags381_2, Erdos23Certificate90H8Core.tagOK381_2, Erdos23Certificate90H8Core.tagLabel381_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host381 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags381_3, Erdos23Certificate90H8Core.tagOK381_3, Erdos23Certificate90H8Core.tagLabel381_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host381 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags381_4, Erdos23Certificate90H8Core.tagOK381_4, Erdos23Certificate90H8Core.tagLabel381_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host381 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags381_5, Erdos23Certificate90H8Core.tagOK381_5, Erdos23Certificate90H8Core.tagLabel381_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host381 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags381_6, Erdos23Certificate90H8Core.tagOK381_6, Erdos23Certificate90H8Core.tagLabel381_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host381 = -2878730020404785512627200000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host381 tags4 tags5).trans Erdos23Certificate90H8Core.number381_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host381 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host381 Erdos23Certificate90H8Core.tags381_5 Erdos23Certificate90H8Core.tagOK381_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host381 tags5).trans (hs.trans Erdos23Certificate90H8Core.number381_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host381 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host381 tags6).trans Erdos23Certificate90H8Core.number381_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host381 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host381 tags6).trans Erdos23Certificate90H8Core.number381_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host381 = -19492345965040477562880000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host381 tags6).trans Erdos23Certificate90H8Core.number381_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host381 = 271149410340577025832960000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host381 tags6).trans Erdos23Certificate90H8Core.number381_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host381 = 472565076692098844805120000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host381 tags6).trans Erdos23Certificate90H8Core.number381_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host381 = -2929502356947710801290466500902912000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host381 tags6).trans Erdos23Certificate90H8Core.number381_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host381 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host381 tags6).trans Erdos23Certificate90H8Core.number381_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host381 = 654641295678919730571677601331691520 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host381 Erdos23Certificate90H8Core.tags381_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host381 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number381_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host381 = 642251218432548237539557387240581120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host381 Erdos23Certificate90H8Core.tags381_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host381 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number381_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host381 = 76325718550099202840749646949580800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host381 Erdos23Certificate90H8Core.tags381_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host381 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number381_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host381 = -360133488433405839338579573698129920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host381 Erdos23Certificate90H8Core.tags381_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host381 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number381_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host381 = 388558253378237709887223933934325760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host381 Erdos23Certificate90H8Core.tags381_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host381 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number381_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host381 = 232915364150212610037583091001907200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host381 Erdos23Certificate90H8Core.tags381_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host381 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number381_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host381 = 398434669416836460783023543061995520 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host381 Erdos23Certificate90H8Core.tags381_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host381 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number381_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host381 = 273770738986503666126858557107875840 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host381 Erdos23Certificate90H8Core.tags381_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host381 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number381_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host381 = 1871106103950066939492717064980480 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host381 Erdos23Certificate90H8Core.tags381_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host381 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number381_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host381 = -1793435316257731306070577832704000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host381 Erdos23Certificate90H8Core.tags381_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host381 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number381_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host381 = 530334075163122392908460755422412800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host381 Erdos23Certificate90H8Core.tags381_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host381 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number381_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host381 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host381 = 2246571976618814288033302734861100800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost381
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host381 = -262743555280125819186684457294080 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host381).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked382 : score (matrix 8 0x65b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host382 = matrix 8 0x65b3 :=
    Erdos23Certificate90H8.padded_eq 0x65b3 Erdos23Certificate90H8Core.padding382 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host382 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host382 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags382_2, Erdos23Certificate90H8Core.tagOK382_2, Erdos23Certificate90H8Core.tagLabel382_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host382 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags382_3, Erdos23Certificate90H8Core.tagOK382_3, Erdos23Certificate90H8Core.tagLabel382_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host382 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags382_4, Erdos23Certificate90H8Core.tagOK382_4, Erdos23Certificate90H8Core.tagLabel382_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host382 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags382_5, Erdos23Certificate90H8Core.tagOK382_5, Erdos23Certificate90H8Core.tagLabel382_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host382 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags382_6, Erdos23Certificate90H8Core.tagOK382_6, Erdos23Certificate90H8Core.tagLabel382_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host382 = 1629345687851411548913664000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host382 tags4 tags5).trans Erdos23Certificate90H8Core.number382_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host382 = 77698622932605480960000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host382 Erdos23Certificate90H8Core.tags382_5 Erdos23Certificate90H8Core.tagOK382_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host382 tags5).trans (hs.trans Erdos23Certificate90H8Core.number382_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host382 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host382 tags6).trans Erdos23Certificate90H8Core.number382_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host382 = 849948104386471820083200000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host382 tags6).trans Erdos23Certificate90H8Core.number382_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host382 = 802057553170649964840960000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host382 tags6).trans Erdos23Certificate90H8Core.number382_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host382 = -1659833378195633708624532095662080000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host382 tags6).trans Erdos23Certificate90H8Core.number382_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host382 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host382 tags6).trans Erdos23Certificate90H8Core.number382_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host382 = 930074129819556263055360000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host382 tags6).trans Erdos23Certificate90H8Core.number382_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host382 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host382 tags6).trans Erdos23Certificate90H8Core.number382_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host382 = -4874805638451249071755795998167531520 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host382 Erdos23Certificate90H8Core.tags382_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host382 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number382_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host382 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host382 Erdos23Certificate90H8Core.tags382_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host382 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number382_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host382 = 91029317332647519151551847622246400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host382 Erdos23Certificate90H8Core.tags382_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host382 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number382_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host382 = 2531551381133320441278145619960463360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host382 Erdos23Certificate90H8Core.tags382_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host382 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number382_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host382 = 797949385192544305651492492473016320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host382 Erdos23Certificate90H8Core.tags382_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host382 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number382_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host382 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host382 Erdos23Certificate90H8Core.tags382_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host382 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number382_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host382 = -615787331986835653102805557590589440 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host382 Erdos23Certificate90H8Core.tags382_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host382 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number382_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host382 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host382 Erdos23Certificate90H8Core.tags382_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host382 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number382_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host382 = -408404959742834999004311987484672000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host382 Erdos23Certificate90H8Core.tags382_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host382 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number382_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host382 = 48402113643075555218743161865113600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host382 Erdos23Certificate90H8Core.tags382_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host382 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number382_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host382 = 1919967694493851042300386449326080000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host382 Erdos23Certificate90H8Core.tags382_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host382 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number382_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host382 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host382 = -2119455454285420397997667319516428800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost382
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host382 = -262772705839889031609387174382080 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host382).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked383 : score (matrix 8 0x80065b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host383 = matrix 8 0x80065b3 :=
    Erdos23Certificate90H8.padded_eq 0x80065b3 Erdos23Certificate90H8Core.padding383 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host383 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host383 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags383_2, Erdos23Certificate90H8Core.tagOK383_2, Erdos23Certificate90H8Core.tagLabel383_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host383 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags383_3, Erdos23Certificate90H8Core.tagOK383_3, Erdos23Certificate90H8Core.tagLabel383_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host383 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags383_4, Erdos23Certificate90H8Core.tagOK383_4, Erdos23Certificate90H8Core.tagLabel383_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host383 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags383_5, Erdos23Certificate90H8Core.tagOK383_5, Erdos23Certificate90H8Core.tagLabel383_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host383 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags383_6, Erdos23Certificate90H8Core.tagOK383_6, Erdos23Certificate90H8Core.tagLabel383_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host383 = -1389964459696708988252160000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host383 tags4 tags5).trans Erdos23Certificate90H8Core.number383_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host383 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host383 Erdos23Certificate90H8Core.tags383_5 Erdos23Certificate90H8Core.tagOK383_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host383 tags5).trans (hs.trans Erdos23Certificate90H8Core.number383_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host383 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host383 tags6).trans Erdos23Certificate90H8Core.number383_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host383 = 893976333411734927338239076276224000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host383 tags6).trans Erdos23Certificate90H8Core.number383_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host383 = 0 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host383 tags6).trans Erdos23Certificate90H8Core.number383_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host383 = -3185663726007779317448147422507008000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host383 tags6).trans Erdos23Certificate90H8Core.number383_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host383 = -2770862324507363560347950993731584000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host383 tags6).trans Erdos23Certificate90H8Core.number383_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host383 = 4370032279682527115750400000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host383 tags6).trans Erdos23Certificate90H8Core.number383_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host383 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host383 tags6).trans Erdos23Certificate90H8Core.number383_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host383 = -2933391904067583261675990302229135360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host383 Erdos23Certificate90H8Core.tags383_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host383 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number383_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host383 = 3119985043616942644469114079997009920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host383 Erdos23Certificate90H8Core.tags383_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host383 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number383_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host383 = 91029317332647519151551847622246400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host383 Erdos23Certificate90H8Core.tags383_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host383 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number383_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host383 = 6649410982554357964451794842647592960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host383 Erdos23Certificate90H8Core.tags383_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host383 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number383_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host383 = 1231744346868965644582408417154826240 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host383 Erdos23Certificate90H8Core.tags383_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host383 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number383_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host383 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host383 Erdos23Certificate90H8Core.tags383_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host383 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number383_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host383 = 156026202474228585934907680962969600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host383 Erdos23Certificate90H8Core.tags383_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host383 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number383_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host383 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host383 Erdos23Certificate90H8Core.tags383_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host383 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number383_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host383 = 262349068085978646577685199350169600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host383 Erdos23Certificate90H8Core.tags383_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host383 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number383_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host383 = -125482416299406227625424451387596800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host383 Erdos23Certificate90H8Core.tags383_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host383 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number383_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host383 = -1318925112339767147590944957412147200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host383 Erdos23Certificate90H8Core.tags383_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host383 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number383_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host383 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host383 = -5050526497323810094122634615429209600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost383
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host383 = -262866215035548807151598685642240 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host383).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked384 : score (matrix 8 0xe5b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host384 = matrix 8 0xe5b3 :=
    Erdos23Certificate90H8.padded_eq 0xe5b3 Erdos23Certificate90H8Core.padding384 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host384 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host384 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags384_2, Erdos23Certificate90H8Core.tagOK384_2, Erdos23Certificate90H8Core.tagLabel384_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host384 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags384_3, Erdos23Certificate90H8Core.tagOK384_3, Erdos23Certificate90H8Core.tagLabel384_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host384 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags384_4, Erdos23Certificate90H8Core.tagOK384_4, Erdos23Certificate90H8Core.tagLabel384_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host384 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags384_5, Erdos23Certificate90H8Core.tagOK384_5, Erdos23Certificate90H8Core.tagLabel384_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host384 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags384_6, Erdos23Certificate90H8Core.tagOK384_6, Erdos23Certificate90H8Core.tagLabel384_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host384 = 370582051376436731403264000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host384 tags4 tags5).trans Erdos23Certificate90H8Core.number384_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host384 = 30216131140457687040000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host384 Erdos23Certificate90H8Core.tags384_5 Erdos23Certificate90H8Core.tagOK384_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host384 tags5).trans (hs.trans Erdos23Certificate90H8Core.number384_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host384 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host384 tags6).trans Erdos23Certificate90H8Core.number384_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host384 = -2452044536004001720320000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host384 tags6).trans Erdos23Certificate90H8Core.number384_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host384 = 369329482114683871123021020249600000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host384 tags6).trans Erdos23Certificate90H8Core.number384_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host384 = 662604729169427210336694156154368000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host384 tags6).trans Erdos23Certificate90H8Core.number384_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host384 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host384 tags6).trans Erdos23Certificate90H8Core.number384_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host384 = 931453130114569383552000000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host384 tags6).trans Erdos23Certificate90H8Core.number384_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host384 = -50031562719105940008960000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host384 tags6).trans Erdos23Certificate90H8Core.number384_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host384 = -1444780043361216789454225775965224960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host384 Erdos23Certificate90H8Core.tags384_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host384 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number384_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host384 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host384 Erdos23Certificate90H8Core.tags384_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host384 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number384_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host384 = 72573546695696896592103044692377600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host384 Erdos23Certificate90H8Core.tags384_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host384 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number384_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host384 = 576500609441222807186723333056634880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host384 Erdos23Certificate90H8Core.tags384_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host384 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number384_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host384 = 27968736728013389259404231500001280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host384 Erdos23Certificate90H8Core.tags384_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host384 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number384_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host384 = 120740814811071716431403056407091200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host384 Erdos23Certificate90H8Core.tags384_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host384 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number384_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host384 = -702676518001337901395386447667527680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host384 Erdos23Certificate90H8Core.tags384_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host384 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number384_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host384 = -77495179467481161388194761683107840 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host384 Erdos23Certificate90H8Core.tags384_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host384 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number384_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host384 = 221412506128318153937114473355089920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host384 Erdos23Certificate90H8Core.tags384_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host384 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number384_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host384 = -200050871329300255862686338397593600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host384 Erdos23Certificate90H8Core.tags384_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host384 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number384_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host384 = 631540898163177205949224143991603200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host384 Erdos23Certificate90H8Core.tags384_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host384 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number384_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host384 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host384 = -2099247624395286652244969145292435200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost384
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host384 = -561811207926657649263791009599123200 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host384).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
