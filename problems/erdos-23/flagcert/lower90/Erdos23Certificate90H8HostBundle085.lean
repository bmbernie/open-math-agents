import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreHost085Pairs
import Erdos23Certificate90H8CoreHost085Grams
import Erdos23Certificate90H8WideWindow075
import Erdos23Certificate90H8CoreHost086Pairs
import Erdos23Certificate90H8CoreHost086Grams
import Erdos23Certificate90H8CoreHost087Pairs
import Erdos23Certificate90H8CoreHost087Grams
import Erdos23Certificate90H8CoreHost088Pairs
import Erdos23Certificate90H8CoreHost088Grams
import Erdos23Certificate90H8CoreHost089Pairs
import Erdos23Certificate90H8CoreHost089Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked85 : score (matrix 8 0x20e113) < 0 := by
  have padded : Erdos23Certificate90H8Core.host85 = matrix 8 0x20e113 :=
    Erdos23Certificate90H8.padded_eq 0x20e113 Erdos23Certificate90H8Core.padding85 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host85 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host85 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags85_2, Erdos23Certificate90H8Core.tagOK85_2, Erdos23Certificate90H8Core.tagLabel85_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host85 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags85_3, Erdos23Certificate90H8Core.tagOK85_3, Erdos23Certificate90H8Core.tagLabel85_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host85 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags85_4, Erdos23Certificate90H8Core.tagOK85_4, Erdos23Certificate90H8Core.tagLabel85_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host85 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags85_5, Erdos23Certificate90H8Core.tagOK85_5, Erdos23Certificate90H8Core.tagLabel85_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host85 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags85_6, Erdos23Certificate90H8Core.tagOK85_6, Erdos23Certificate90H8Core.tagLabel85_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host85 = 1573751975662163377833984000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host85 tags4 tags5).trans Erdos23Certificate90H8Core.number85_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host85 = 47482491792147793920000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host85 Erdos23Certificate90H8Core.tags85_5 Erdos23Certificate90H8Core.tagOK85_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host85 tags5).trans (hs.trans Erdos23Certificate90H8Core.number85_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host85 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host85 tags6).trans Erdos23Certificate90H8Core.number85_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host85 = -1293584959840517203324134729185280000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host85 tags6).trans Erdos23Certificate90H8Core.number85_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host85 = -458922974815147254214594405211136000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host85 tags6).trans Erdos23Certificate90H8Core.number85_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host85 = -36106646056660217364480000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host85 tags6).trans Erdos23Certificate90H8Core.number85_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host85 = 458219962563555595898880000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host85 tags6).trans Erdos23Certificate90H8Core.number85_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host85 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host85 tags6).trans Erdos23Certificate90H8Core.number85_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host85 = -973531408015266037217280000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host85 tags6).trans Erdos23Certificate90H8Core.number85_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host85 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host85 Erdos23Certificate90H8Core.tags85_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host85 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number85_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host85 = -588676938204575648273669492463083520 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host85 Erdos23Certificate90H8Core.tags85_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host85 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number85_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host85 = -89262378821191939191438374132121600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host85 Erdos23Certificate90H8Core.tags85_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host85 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number85_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host85 = 1117699385201720138646493124029194240 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host85 Erdos23Certificate90H8Core.tags85_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host85 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number85_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host85 = -137141558244615304161538045357178880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host85 Erdos23Certificate90H8Core.tags85_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host85 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number85_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host85 = -12521464699534154083136758434508800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host85 Erdos23Certificate90H8Core.tags85_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host85 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number85_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host85 = 639913422630148132054742076726190080 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host85 Erdos23Certificate90H8Core.tags85_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host85 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number85_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host85 = -70865154250117819904780440437104640 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host85 Erdos23Certificate90H8Core.tags85_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host85 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number85_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host85 = -247933195491956426702967921826406400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host85 Erdos23Certificate90H8Core.tags85_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host85 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number85_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host85 = -187096930845895917898945507631001600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host85 Erdos23Certificate90H8Core.tags85_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host85 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number85_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host85 = 68718101846356838809137269676441600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host85 Erdos23Certificate90H8Core.tags85_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host85 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number85_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host85 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host85 = 189595578023756342144541077283532800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost85
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host85 = -262691565629703029188126962462720 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host85).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked86 : score (matrix 8 0x40e113) < 0 := by
  have padded : Erdos23Certificate90H8Core.host86 = matrix 8 0x40e113 :=
    Erdos23Certificate90H8.padded_eq 0x40e113 Erdos23Certificate90H8Core.padding86 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host86 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host86 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags86_2, Erdos23Certificate90H8Core.tagOK86_2, Erdos23Certificate90H8Core.tagLabel86_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host86 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags86_3, Erdos23Certificate90H8Core.tagOK86_3, Erdos23Certificate90H8Core.tagLabel86_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host86 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags86_4, Erdos23Certificate90H8Core.tagOK86_4, Erdos23Certificate90H8Core.tagLabel86_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host86 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags86_5, Erdos23Certificate90H8Core.tagOK86_5, Erdos23Certificate90H8Core.tagLabel86_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host86 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags86_6, Erdos23Certificate90H8Core.tagOK86_6, Erdos23Certificate90H8Core.tagLabel86_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host86 = 604063916215542310606848000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host86 tags4 tags5).trans Erdos23Certificate90H8Core.number86_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host86 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host86 Erdos23Certificate90H8Core.tags86_5 Erdos23Certificate90H8Core.tagOK86_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host86 tags5).trans (hs.trans Erdos23Certificate90H8Core.number86_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host86 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host86 tags6).trans Erdos23Certificate90H8Core.number86_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host86 = -361900184333762273633280000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host86 tags6).trans Erdos23Certificate90H8Core.number86_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host86 = -315060812823313470735360000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host86 tags6).trans Erdos23Certificate90H8Core.number86_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host86 = 248266604752116746019840000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host86 tags6).trans Erdos23Certificate90H8Core.number86_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host86 = 778712670676662841405440000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host86 tags6).trans Erdos23Certificate90H8Core.number86_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host86 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host86 tags6).trans Erdos23Certificate90H8Core.number86_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host86 = -352776500766910678717338662854656000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host86 tags6).trans Erdos23Certificate90H8Core.number86_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host86 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host86 Erdos23Certificate90H8Core.tags86_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host86 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number86_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host86 = 745852041827760978275952070910545920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host86 Erdos23Certificate90H8Core.tags86_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host86 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number86_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host86 = -10491188524789770577889518200422400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host86 Erdos23Certificate90H8Core.tags86_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host86 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number86_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host86 = 61964978251693371675042512115302400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host86 Erdos23Certificate90H8Core.tags86_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host86 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number86_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host86 = -17098250401463110887051358744657920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host86 Erdos23Certificate90H8Core.tags86_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host86 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number86_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host86 = 19163151194716931451377247598694400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host86 Erdos23Certificate90H8Core.tags86_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host86 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number86_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host86 = -386801660141898936808743950352814080 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host86 Erdos23Certificate90H8Core.tags86_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host86 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number86_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host86 = -213877472456119616725761748663603200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host86 Erdos23Certificate90H8Core.tags86_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host86 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number86_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host86 = 31800252897681602267152028549160960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host86 Erdos23Certificate90H8Core.tags86_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host86 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number86_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host86 = -101985313731358678859338578390528000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host86 Erdos23Certificate90H8Core.tags86_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host86 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number86_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host86 = 119002412683650240409439114507059200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host86 Erdos23Certificate90H8Core.tags86_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host86 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number86_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host86 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host86 = -849097868626493409916583967126643200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost86
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host86 = -263223306284924750256810652561920 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host86).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked87 : score (matrix 8 0x100e113) < 0 := by
  have padded : Erdos23Certificate90H8Core.host87 = matrix 8 0x100e113 :=
    Erdos23Certificate90H8.padded_eq 0x100e113 Erdos23Certificate90H8Core.padding87 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host87 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host87 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags87_2, Erdos23Certificate90H8Core.tagOK87_2, Erdos23Certificate90H8Core.tagLabel87_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host87 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags87_3, Erdos23Certificate90H8Core.tagOK87_3, Erdos23Certificate90H8Core.tagLabel87_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host87 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags87_4, Erdos23Certificate90H8Core.tagOK87_4, Erdos23Certificate90H8Core.tagLabel87_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host87 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags87_5, Erdos23Certificate90H8Core.tagOK87_5, Erdos23Certificate90H8Core.tagLabel87_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host87 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags87_6, Erdos23Certificate90H8Core.tagOK87_6, Erdos23Certificate90H8Core.tagLabel87_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host87 = 236189516281955023011840000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host87 tags4 tags5).trans Erdos23Certificate90H8Core.number87_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host87 = 47482491792147793920000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host87 Erdos23Certificate90H8Core.tags87_5 Erdos23Certificate90H8Core.tagOK87_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host87 tags5).trans (hs.trans Erdos23Certificate90H8Core.number87_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host87 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host87 tags6).trans Erdos23Certificate90H8Core.number87_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host87 = 191222495259251634984960000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host87 tags6).trans Erdos23Certificate90H8Core.number87_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host87 = -342617068236950362376911377630720000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host87 tags6).trans Erdos23Certificate90H8Core.number87_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host87 = 692796271212167920680960000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host87 tags6).trans Erdos23Certificate90H8Core.number87_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host87 = 473713066943265599493120000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host87 tags6).trans Erdos23Certificate90H8Core.number87_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host87 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host87 tags6).trans Erdos23Certificate90H8Core.number87_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host87 = -73253591360682124184672883075072000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host87 tags6).trans Erdos23Certificate90H8Core.number87_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host87 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host87 Erdos23Certificate90H8Core.tags87_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host87 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number87_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host87 = 447234338789171694403601353168435200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host87 Erdos23Certificate90H8Core.tags87_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host87 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number87_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host87 = -8369366297400404344952217383731200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host87 Erdos23Certificate90H8Core.tags87_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host87 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number87_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host87 = -660006588446286869167812527331962880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host87 Erdos23Certificate90H8Core.tags87_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host87 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number87_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host87 = -26840796060208355413854200241315840 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host87 Erdos23Certificate90H8Core.tags87_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host87 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number87_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host87 = 6598410571335407444125591492915200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host87 Erdos23Certificate90H8Core.tags87_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host87 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number87_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host87 = -185311032925722370480989251595509760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host87 Erdos23Certificate90H8Core.tags87_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host87 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number87_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host87 = 163653096227230410321473625991127040 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host87 Erdos23Certificate90H8Core.tags87_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host87 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number87_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host87 = -23503121759722530689062109105433600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host87 Erdos23Certificate90H8Core.tags87_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host87 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number87_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host87 = -116404168193041549283958579975475200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host87 Erdos23Certificate90H8Core.tags87_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host87 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number87_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host87 = -180454975914236096982169889626521600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host87 Erdos23Certificate90H8Core.tags87_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host87 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number87_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host87 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host87 = -642391847088514857559707767749094400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost87
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host87 = -262869206240036224010233062359040 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host87).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked88 : score (matrix 8 0x400e113) < 0 := by
  have padded : Erdos23Certificate90H8Core.host88 = matrix 8 0x400e113 :=
    Erdos23Certificate90H8.padded_eq 0x400e113 Erdos23Certificate90H8Core.padding88 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host88 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host88 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags88_2, Erdos23Certificate90H8Core.tagOK88_2, Erdos23Certificate90H8Core.tagLabel88_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host88 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags88_3, Erdos23Certificate90H8Core.tagOK88_3, Erdos23Certificate90H8Core.tagLabel88_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host88 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags88_4, Erdos23Certificate90H8Core.tagOK88_4, Erdos23Certificate90H8Core.tagLabel88_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host88 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags88_5, Erdos23Certificate90H8Core.tagOK88_5, Erdos23Certificate90H8Core.tagLabel88_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host88 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags88_6, Erdos23Certificate90H8Core.tagOK88_6, Erdos23Certificate90H8Core.tagLabel88_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host88 = 1328533505681222722387968000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host88 tags4 tags5).trans Erdos23Certificate90H8Core.number88_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host88 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host88 Erdos23Certificate90H8Core.tags88_5 Erdos23Certificate90H8Core.tagOK88_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host88 tags5).trans (hs.trans Erdos23Certificate90H8Core.number88_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host88 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host88 tags6).trans Erdos23Certificate90H8Core.number88_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host88 = -204861242165709786078501904011264000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host88 tags6).trans Erdos23Certificate90H8Core.number88_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host88 = 926220344551891202967513498851328000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host88 tags6).trans Erdos23Certificate90H8Core.number88_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host88 = -510006375550325570273280000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host88 tags6).trans Erdos23Certificate90H8Core.number88_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host88 = 854038239010608562606080000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host88 tags6).trans Erdos23Certificate90H8Core.number88_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host88 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host88 tags6).trans Erdos23Certificate90H8Core.number88_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host88 = 681204138921493977968640000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host88 tags6).trans Erdos23Certificate90H8Core.number88_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host88 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host88 Erdos23Certificate90H8Core.tags88_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host88 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number88_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host88 = 755156383795961168153963229005967360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host88 Erdos23Certificate90H8Core.tags88_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host88 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number88_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host88 = -8837393285132155661803331243212800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host88 Erdos23Certificate90H8Core.tags88_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host88 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number88_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host88 = 212108306288418601534247593745203200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host88 Erdos23Certificate90H8Core.tags88_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host88 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number88_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host88 = 97852334840969012282109156630528000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host88 Erdos23Certificate90H8Core.tags88_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host88 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number88_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host88 = 69867377077832286602331327812812800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host88 Erdos23Certificate90H8Core.tags88_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host88 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number88_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host88 = -1089204916087806811775399807785082880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host88 Erdos23Certificate90H8Core.tags88_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host88 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number88_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host88 = -486426522077474143297324633971425280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host88 Erdos23Certificate90H8Core.tags88_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host88 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number88_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host88 = 94001083357855813034905701405880320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host88 Erdos23Certificate90H8Core.tags88_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host88 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number88_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host88 = -258482222079623500726952920408780800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host88 Erdos23Certificate90H8Core.tags88_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host88 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number88_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host88 = -435191884975895404406677816482201600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host88 Erdos23Certificate90H8Core.tags88_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host88 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number88_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host88 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host88 = -2026234541060211899004278184160128000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost88
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host88 = -263383755925923686460090610375680 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host88).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked89 : score (matrix 8 0x800e113) < 0 := by
  have padded : Erdos23Certificate90H8Core.host89 = matrix 8 0x800e113 :=
    Erdos23Certificate90H8.padded_eq 0x800e113 Erdos23Certificate90H8Core.padding89 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host89 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host89 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags89_2, Erdos23Certificate90H8Core.tagOK89_2, Erdos23Certificate90H8Core.tagLabel89_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host89 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags89_3, Erdos23Certificate90H8Core.tagOK89_3, Erdos23Certificate90H8Core.tagLabel89_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host89 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags89_4, Erdos23Certificate90H8Core.tagOK89_4, Erdos23Certificate90H8Core.tagLabel89_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host89 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags89_5, Erdos23Certificate90H8Core.tagOK89_5, Erdos23Certificate90H8Core.tagLabel89_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host89 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags89_6, Erdos23Certificate90H8Core.tagOK89_6, Erdos23Certificate90H8Core.tagLabel89_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host89 = -732835168092068622400512000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host89 tags4 tags5).trans Erdos23Certificate90H8Core.number89_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host89 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host89 Erdos23Certificate90H8Core.tags89_5 Erdos23Certificate90H8Core.tagOK89_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host89 tags5).trans (hs.trans Erdos23Certificate90H8Core.number89_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host89 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host89 tags6).trans Erdos23Certificate90H8Core.number89_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host89 = -183530667330670717854720000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host89 tags6).trans Erdos23Certificate90H8Core.number89_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host89 = 1532019872779153717848815114496000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host89 tags6).trans Erdos23Certificate90H8Core.number89_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host89 = -746619984172825826244518663327232000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host89 tags6).trans Erdos23Certificate90H8Core.number89_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host89 = 382256917852766009518080000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host89 tags6).trans Erdos23Certificate90H8Core.number89_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host89 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host89 tags6).trans Erdos23Certificate90H8Core.number89_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host89 = 394804222403444882557867343351808000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host89 tags6).trans Erdos23Certificate90H8Core.number89_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host89 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host89 Erdos23Certificate90H8Core.tags89_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host89 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number89_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host89 = 109959500742620143361409219365867520 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host89 Erdos23Certificate90H8Core.tags89_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host89 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number89_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host89 = -98562756416111022379547645838950400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host89 Erdos23Certificate90H8Core.tags89_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host89 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number89_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host89 = 762649285786804686129683525777940480 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host89 Erdos23Certificate90H8Core.tags89_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host89 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number89_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host89 = 70892417206678093991878081673809920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host89 Erdos23Certificate90H8Core.tags89_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host89 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number89_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host89 = -26964385357633348612136416530278400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host89 Erdos23Certificate90H8Core.tags89_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host89 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number89_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host89 = 133422839848508471170303529637089280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host89 Erdos23Certificate90H8Core.tags89_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host89 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number89_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host89 = -978979848230787600436023785953075200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host89 Erdos23Certificate90H8Core.tags89_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host89 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number89_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host89 = -41724850279305047064485082811745280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host89 Erdos23Certificate90H8Core.tags89_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host89 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number89_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host89 = 51831306347338510748416244441088000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host89 Erdos23Certificate90H8Core.tags89_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host89 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number89_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host89 = 8845333820414096543680390830489600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host89 Erdos23Certificate90H8Core.tags89_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host89 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number89_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host89 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host89 = -637727253068778107502522496016160000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost89
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host89 = -263216160451680624332640903348480 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host89).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
