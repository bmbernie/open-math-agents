import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreHost335Pairs
import Erdos23Certificate90H8CoreHost335Grams
import Erdos23Certificate90H8WideWindow330
import Erdos23Certificate90H8CoreHost336Pairs
import Erdos23Certificate90H8CoreHost336Grams
import Erdos23Certificate90H8CoreHost337Pairs
import Erdos23Certificate90H8CoreHost337Grams
import Erdos23Certificate90H8CoreHost338Pairs
import Erdos23Certificate90H8CoreHost338Grams
import Erdos23Certificate90H8CoreHost339Pairs
import Erdos23Certificate90H8CoreHost339Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked335 : score (matrix 8 0x80119b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host335 = matrix 8 0x80119b3 :=
    Erdos23Certificate90H8.padded_eq 0x80119b3 Erdos23Certificate90H8Core.padding335 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host335 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host335 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags335_2, Erdos23Certificate90H8Core.tagOK335_2, Erdos23Certificate90H8Core.tagLabel335_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host335 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags335_3, Erdos23Certificate90H8Core.tagOK335_3, Erdos23Certificate90H8Core.tagLabel335_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host335 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags335_4, Erdos23Certificate90H8Core.tagOK335_4, Erdos23Certificate90H8Core.tagLabel335_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host335 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags335_5, Erdos23Certificate90H8Core.tagOK335_5, Erdos23Certificate90H8Core.tagLabel335_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host335 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags335_6, Erdos23Certificate90H8Core.tagOK335_6, Erdos23Certificate90H8Core.tagLabel335_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host335 = 626047361699221200549888000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host335 tags4 tags5).trans Erdos23Certificate90H8Core.number335_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host335 = -12949770488767580160000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host335 Erdos23Certificate90H8Core.tags335_5 Erdos23Certificate90H8Core.tagOK335_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host335 tags5).trans (hs.trans Erdos23Certificate90H8Core.number335_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host335 = -1200834665755542171002880000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host335 tags6).trans Erdos23Certificate90H8Core.number335_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host335 = -3184295403743608892987067453702144000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host335 tags6).trans Erdos23Certificate90H8Core.number335_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host335 = 819512475465801205186560000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host335 tags6).trans Erdos23Certificate90H8Core.number335_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host335 = -1912306033886160408679646696927232000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host335 tags6).trans Erdos23Certificate90H8Core.number335_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host335 = -497016768716312320143360000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host335 tags6).trans Erdos23Certificate90H8Core.number335_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host335 = 7449124164859325830212270625771008000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host335 tags6).trans Erdos23Certificate90H8Core.number335_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host335 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host335 tags6).trans Erdos23Certificate90H8Core.number335_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host335 = -887180081081764655805005026788618240 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host335 Erdos23Certificate90H8Core.tags335_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host335 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number335_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host335 = -272292557265579862696372374642278400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host335 Erdos23Certificate90H8Core.tags335_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host335 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number335_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host335 = 2957724675507603535383530844979200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host335 Erdos23Certificate90H8Core.tags335_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host335 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number335_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host335 = -949190618534487037933889878456320000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host335 Erdos23Certificate90H8Core.tags335_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host335 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number335_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host335 = 301291550698431660521589418689699840 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host335 Erdos23Certificate90H8Core.tags335_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host335 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number335_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host335 = 16956073551727032564032196197068800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host335 Erdos23Certificate90H8Core.tags335_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host335 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number335_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host335 = -154088886404645735578870966313656320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host335 Erdos23Certificate90H8Core.tags335_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host335 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number335_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host335 = -1286788328791615817775089102005862400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host335 Erdos23Certificate90H8Core.tags335_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host335 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number335_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host335 = 42326271341581827626453881994158080 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host335 Erdos23Certificate90H8Core.tags335_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host335 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number335_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host335 = 615670873942003641322158794711961600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host335 Erdos23Certificate90H8Core.tags335_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host335 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number335_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host335 = -592418124339886581132766511451340800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host335 Erdos23Certificate90H8Core.tags335_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host335 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number335_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host335 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host335 = 1075211724763265540670501205616985600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost335
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host335 = -263018011505521706110356461591040 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host335).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked336 : score (matrix 8 0x319b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host336 = matrix 8 0x319b3 :=
    Erdos23Certificate90H8.padded_eq 0x319b3 Erdos23Certificate90H8Core.padding336 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host336 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host336 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags336_2, Erdos23Certificate90H8Core.tagOK336_2, Erdos23Certificate90H8Core.tagLabel336_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host336 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags336_3, Erdos23Certificate90H8Core.tagOK336_3, Erdos23Certificate90H8Core.tagLabel336_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host336 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags336_4, Erdos23Certificate90H8Core.tagOK336_4, Erdos23Certificate90H8Core.tagLabel336_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host336 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags336_5, Erdos23Certificate90H8Core.tagOK336_5, Erdos23Certificate90H8Core.tagLabel336_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host336 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags336_6, Erdos23Certificate90H8Core.tagOK336_6, Erdos23Certificate90H8Core.tagLabel336_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host336 = -1169936942555296265011200000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host336 tags4 tags5).trans Erdos23Certificate90H8Core.number336_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host336 = -552523540854083420160000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host336 Erdos23Certificate90H8Core.tags336_5 Erdos23Certificate90H8Core.tagOK336_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host336 tags5).trans (hs.trans Erdos23Certificate90H8Core.number336_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host336 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host336 tags6).trans Erdos23Certificate90H8Core.number336_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host336 = 2062750491794612135577600000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host336 tags6).trans Erdos23Certificate90H8Core.number336_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host336 = 0 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host336 tags6).trans Erdos23Certificate90H8Core.number336_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host336 = 5022833604321182663354112961136640000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host336 tags6).trans Erdos23Certificate90H8Core.number336_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host336 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host336 tags6).trans Erdos23Certificate90H8Core.number336_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host336 = -8480630977361965430965165861048320000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host336 tags6).trans Erdos23Certificate90H8Core.number336_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host336 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host336 tags6).trans Erdos23Certificate90H8Core.number336_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host336 = -8434799005179001020212305757564928000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host336 Erdos23Certificate90H8Core.tags336_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host336 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number336_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host336 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host336 Erdos23Certificate90H8Core.tags336_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host336 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number336_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host336 = 39302887711274715436265428549632000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host336 Erdos23Certificate90H8Core.tags336_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host336 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number336_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host336 = 5635508476272963551989528432379904000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host336 Erdos23Certificate90H8Core.tags336_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host336 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number336_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host336 = -387785706776332030076625910082764800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host336 Erdos23Certificate90H8Core.tags336_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host336 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number336_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host336 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host336 Erdos23Certificate90H8Core.tags336_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host336 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number336_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host336 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host336 Erdos23Certificate90H8Core.tags336_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host336 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number336_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host336 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host336 Erdos23Certificate90H8Core.tags336_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host336 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number336_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host336 = 814150190576224755964532507228928000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host336 Erdos23Certificate90H8Core.tags336_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host336 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number336_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host336 = 547876719605936999296749417071616000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host336 Erdos23Certificate90H8Core.tags336_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host336 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number336_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host336 = 19414307277171592396601781288960000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host336 Erdos23Certificate90H8Core.tags336_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host336 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number336_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host336 = -3063785772629843757619200000000000000 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host336 = 7947362103376030881363785488707648000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost336
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host336 = -263164421124628665321512332684800 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host336).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked337 : score (matrix 8 0x2319b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host337 = matrix 8 0x2319b3 :=
    Erdos23Certificate90H8.padded_eq 0x2319b3 Erdos23Certificate90H8Core.padding337 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host337 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host337 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags337_2, Erdos23Certificate90H8Core.tagOK337_2, Erdos23Certificate90H8Core.tagLabel337_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host337 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags337_3, Erdos23Certificate90H8Core.tagOK337_3, Erdos23Certificate90H8Core.tagLabel337_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host337 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags337_4, Erdos23Certificate90H8Core.tagOK337_4, Erdos23Certificate90H8Core.tagLabel337_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host337 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags337_5, Erdos23Certificate90H8Core.tagOK337_5, Erdos23Certificate90H8Core.tagLabel337_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host337 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags337_6, Erdos23Certificate90H8Core.tagOK337_6, Erdos23Certificate90H8Core.tagLabel337_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host337 = 377915018240421325762560000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host337 tags4 tags5).trans Erdos23Certificate90H8Core.number337_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host337 = -103598163910140641280000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host337 Erdos23Certificate90H8Core.tags337_5 Erdos23Certificate90H8Core.tagOK337_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host337 tags5).trans (hs.trans Erdos23Certificate90H8Core.number337_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host337 = -1108901030387249460049920000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host337 tags6).trans Erdos23Certificate90H8Core.number337_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host337 = 620934239158118702530560000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host337 tags6).trans Erdos23Certificate90H8Core.number337_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host337 = 1764595410882007433748480000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host337 tags6).trans Erdos23Certificate90H8Core.number337_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host337 = -1341272867082914205780011379671040000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host337 tags6).trans Erdos23Certificate90H8Core.number337_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host337 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host337 tags6).trans Erdos23Certificate90H8Core.number337_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host337 = 1061849388949469129158997327327232000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host337 tags6).trans Erdos23Certificate90H8Core.number337_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host337 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host337 tags6).trans Erdos23Certificate90H8Core.number337_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host337 = -5798476970615094616812303890165882880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host337 Erdos23Certificate90H8Core.tags337_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host337 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number337_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host337 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host337 Erdos23Certificate90H8Core.tags337_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host337 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number337_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host337 = 36056335970828939510826081062092800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host337 Erdos23Certificate90H8Core.tags337_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host337 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number337_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host337 = -2894022620902958675245331470896660480 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host337 Erdos23Certificate90H8Core.tags337_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host337 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number337_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host337 = 2181808482119150716355461387989073920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host337 Erdos23Certificate90H8Core.tags337_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host337 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number337_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host337 = -25533087460087757237547879991910400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host337 Erdos23Certificate90H8Core.tags337_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host337 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number337_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host337 = 2635679905329793512914292817671413760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host337 Erdos23Certificate90H8Core.tags337_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host337 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number337_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host337 = 1256906152081990903756090287469363200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host337 Erdos23Certificate90H8Core.tags337_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host337 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number337_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host337 = -916288274961442530404574750987079680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host337 Erdos23Certificate90H8Core.tags337_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host337 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number337_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host337 = 502991567900941863105188031744000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host337 Erdos23Certificate90H8Core.tags337_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host337 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number337_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host337 = -611679604601828222561372902273843200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host337 Erdos23Certificate90H8Core.tags337_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host337 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number337_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host337 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host337 = 2360773321370606876269300059530188800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost337
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host337 = -262797918386706259306281193052160 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host337).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked338 : score (matrix 8 0x4319b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host338 = matrix 8 0x4319b3 :=
    Erdos23Certificate90H8.padded_eq 0x4319b3 Erdos23Certificate90H8Core.padding338 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host338 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host338 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags338_2, Erdos23Certificate90H8Core.tagOK338_2, Erdos23Certificate90H8Core.tagLabel338_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host338 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags338_3, Erdos23Certificate90H8Core.tagOK338_3, Erdos23Certificate90H8Core.tagLabel338_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host338 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags338_4, Erdos23Certificate90H8Core.tagOK338_4, Erdos23Certificate90H8Core.tagLabel338_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host338 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags338_5, Erdos23Certificate90H8Core.tagOK338_5, Erdos23Certificate90H8Core.tagLabel338_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host338 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags338_6, Erdos23Certificate90H8Core.tagOK338_6, Erdos23Certificate90H8Core.tagLabel338_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host338 = -1901147531652356430643200000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host338 tags4 tags5).trans Erdos23Certificate90H8Core.number338_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host338 = -677704655578836695040000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host338 Erdos23Certificate90H8Core.tags338_5 Erdos23Certificate90H8Core.tagOK338_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host338 tags5).trans (hs.trans Erdos23Certificate90H8Core.number338_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host338 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host338 tags6).trans Erdos23Certificate90H8Core.number338_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host338 = -1876824602457738190709760000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host338 tags6).trans Erdos23Certificate90H8Core.number338_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host338 = 0 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host338 tags6).trans Erdos23Certificate90H8Core.number338_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host338 = -2553228881102136061440000000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host338 tags6).trans Erdos23Certificate90H8Core.number338_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host338 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host338 tags6).trans Erdos23Certificate90H8Core.number338_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host338 = -7634829246179311360482733043642880000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host338 tags6).trans Erdos23Certificate90H8Core.number338_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host338 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host338 tags6).trans Erdos23Certificate90H8Core.number338_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host338 = 3382655614041055036612970471159808000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host338 Erdos23Certificate90H8Core.tags338_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host338 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number338_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host338 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host338 Erdos23Certificate90H8Core.tags338_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host338 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number338_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host338 = 641521441906922296533336348672000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host338 Erdos23Certificate90H8Core.tags338_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host338 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number338_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host338 = 516821949712403652658816109150208000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host338 Erdos23Certificate90H8Core.tags338_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host338 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number338_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host338 = -2458585853586073805604276044711116800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host338 Erdos23Certificate90H8Core.tags338_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host338 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number338_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host338 = 180333060989360599864289852789760000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host338 Erdos23Certificate90H8Core.tags338_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host338 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number338_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host338 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host338 Erdos23Certificate90H8Core.tags338_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host338 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number338_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host338 = 3651073846951606930248350337368064000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host338 Erdos23Certificate90H8Core.tags338_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host338 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number338_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host338 = 1770715871518608228504221005287628800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host338 Erdos23Certificate90H8Core.tags338_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host338 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number338_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host338 = -333550366305229628980600077923328000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host338 Erdos23Certificate90H8Core.tags338_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host338 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number338_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host338 = 265918834132282933024836472012800000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host338 Erdos23Certificate90H8Core.tags338_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host338 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number338_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host338 = -3095142798522691435115520000000000000 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host338 = 10121710773609348772617591242122944000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost338
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host338 = -262542522785157951677327714112000 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host338).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked339 : score (matrix 8 0xc319b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host339 = matrix 8 0xc319b3 :=
    Erdos23Certificate90H8.padded_eq 0xc319b3 Erdos23Certificate90H8Core.padding339 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host339 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host339 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags339_2, Erdos23Certificate90H8Core.tagOK339_2, Erdos23Certificate90H8Core.tagLabel339_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host339 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags339_3, Erdos23Certificate90H8Core.tagOK339_3, Erdos23Certificate90H8Core.tagLabel339_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host339 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags339_4, Erdos23Certificate90H8Core.tagOK339_4, Erdos23Certificate90H8Core.tagLabel339_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host339 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags339_5, Erdos23Certificate90H8Core.tagOK339_5, Erdos23Certificate90H8Core.tagLabel339_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host339 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags339_6, Erdos23Certificate90H8Core.tagOK339_6, Erdos23Certificate90H8Core.tagLabel339_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host339 = -2632358120749416596275200000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host339 tags4 tags5).trans Erdos23Certificate90H8Core.number339_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host339 = -802885770303589969920000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host339 Erdos23Certificate90H8Core.tags339_5 Erdos23Certificate90H8Core.tagOK339_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host339 tags5).trans (hs.trans Erdos23Certificate90H8Core.number339_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host339 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host339 tags6).trans Erdos23Certificate90H8Core.number339_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host339 = -6888853379707173836881920000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host339 tags6).trans Erdos23Certificate90H8Core.number339_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host339 = 0 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host339 tags6).trans Erdos23Certificate90H8Core.number339_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host339 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host339 tags6).trans Erdos23Certificate90H8Core.number339_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host339 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host339 tags6).trans Erdos23Certificate90H8Core.number339_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host339 = -21457436114524409266708300051906560000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host339 tags6).trans Erdos23Certificate90H8Core.number339_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host339 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host339 tags6).trans Erdos23Certificate90H8Core.number339_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host339 = 25822469580824173750128505716295680000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host339 Erdos23Certificate90H8Core.tags339_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host339 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number339_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host339 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host339 Erdos23Certificate90H8Core.tags339_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host339 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number339_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host339 = 1472018578323896004399664128000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host339 Erdos23Certificate90H8Core.tags339_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host339 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number339_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host339 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host339 Erdos23Certificate90H8Core.tags339_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host339 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number339_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host339 = -13608331809639395998621667844980736000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host339 Erdos23Certificate90H8Core.tags339_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host339 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number339_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host339 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host339 Erdos23Certificate90H8Core.tags339_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host339 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number339_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host339 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host339 Erdos23Certificate90H8Core.tags339_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host339 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number339_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host339 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host339 Erdos23Certificate90H8Core.tags339_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host339 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number339_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host339 = 11203364585516519936202937910001561600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host339 Erdos23Certificate90H8Core.tags339_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host339 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number339_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host339 = 227293044956375495858691943541760000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host339 Erdos23Certificate90H8Core.tags339_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host339 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number339_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host339 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host339 Erdos23Certificate90H8Core.tags339_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host339 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number339_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host339 = -3126499824415539112611840000000000000 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host339 = 9790957786958926594143118692535296000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost339
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host339 = -261442759633000286009506512998400 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host339).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
