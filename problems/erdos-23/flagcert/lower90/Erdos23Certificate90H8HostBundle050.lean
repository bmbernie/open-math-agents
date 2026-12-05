import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreHost050Pairs
import Erdos23Certificate90H8CoreHost050Grams
import Erdos23Certificate90H8WideWindow045
import Erdos23Certificate90H8CoreHost051Pairs
import Erdos23Certificate90H8CoreHost051Grams
import Erdos23Certificate90H8CoreHost052Pairs
import Erdos23Certificate90H8CoreHost052Grams
import Erdos23Certificate90H8CoreHost053Pairs
import Erdos23Certificate90H8CoreHost053Grams
import Erdos23Certificate90H8CoreHost054Pairs
import Erdos23Certificate90H8CoreHost054Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked50 : score (matrix 8 0x410084b) < 0 := by
  have padded : Erdos23Certificate90H8Core.host50 = matrix 8 0x410084b :=
    Erdos23Certificate90H8.padded_eq 0x410084b Erdos23Certificate90H8Core.padding50 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host50 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host50 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags50_2, Erdos23Certificate90H8Core.tagOK50_2, Erdos23Certificate90H8Core.tagLabel50_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host50 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags50_3, Erdos23Certificate90H8Core.tagOK50_3, Erdos23Certificate90H8Core.tagLabel50_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host50 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags50_4, Erdos23Certificate90H8Core.tagOK50_4, Erdos23Certificate90H8Core.tagLabel50_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host50 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags50_5, Erdos23Certificate90H8Core.tagOK50_5, Erdos23Certificate90H8Core.tagLabel50_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host50 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags50_6, Erdos23Certificate90H8Core.tagOK50_6, Erdos23Certificate90H8Core.tagLabel50_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host50 = 1413343102878156588171264000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host50 tags4 tags5).trans Erdos23Certificate90H8Core.number50_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host50 = -176980196679823595520000000000000000 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host50 tags5).trans Erdos23Certificate90H8Core.number50_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host50 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host50 tags6).trans Erdos23Certificate90H8Core.number50_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host50 = -525335462113324223253090346638336000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host50 tags6).trans Erdos23Certificate90H8Core.number50_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host50 = 1118390583343960075732202286019584000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host50 tags6).trans Erdos23Certificate90H8Core.number50_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host50 = -1340459234853510569656320000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host50 tags6).trans Erdos23Certificate90H8Core.number50_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host50 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host50 tags6).trans Erdos23Certificate90H8Core.number50_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host50 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host50 tags6).trans Erdos23Certificate90H8Core.number50_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host50 = -255724732476755200834560000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host50 tags6).trans Erdos23Certificate90H8Core.number50_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host50 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host50 Erdos23Certificate90H8Core.tags50_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host50 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number50_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host50 = 1792274137142513555902880272405340160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host50 Erdos23Certificate90H8Core.tags50_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host50 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number50_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host50 = 57632649916953215524595490511257600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host50 Erdos23Certificate90H8Core.tags50_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host50 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number50_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host50 = 257167325594616815526154718874624000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host50 Erdos23Certificate90H8Core.tags50_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host50 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number50_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host50 = -12235676127800764527240378169651200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host50 Erdos23Certificate90H8Core.tags50_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host50 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number50_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host50 = -9732568189655095450574735773900800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host50 Erdos23Certificate90H8Core.tags50_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host50 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number50_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host50 = -978375162878585399947378987369082880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host50 Erdos23Certificate90H8Core.tags50_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host50 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number50_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host50 = 1289555702527639602536017541053378560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host50 Erdos23Certificate90H8Core.tags50_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host50 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number50_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host50 = 136265793410644890383849421574195200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host50 Erdos23Certificate90H8Core.tags50_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host50 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number50_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host50 = -121105130445423664741026888023808000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host50 Erdos23Certificate90H8Core.tags50_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host50 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number50_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host50 = -395523360993500957043899414957260800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host50 Erdos23Certificate90H8Core.tags50_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host50 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number50_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host50 = -2969714694951300725130240000000000000 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host50 = 720293692430789883482857526246054400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost50
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host50 = -263232464405568844509494247605760 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host50).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked51 : score (matrix 8 0x810084b) < 0 := by
  have padded : Erdos23Certificate90H8Core.host51 = matrix 8 0x810084b :=
    Erdos23Certificate90H8.padded_eq 0x810084b Erdos23Certificate90H8Core.padding51 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host51 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host51 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags51_2, Erdos23Certificate90H8Core.tagOK51_2, Erdos23Certificate90H8Core.tagLabel51_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host51 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags51_3, Erdos23Certificate90H8Core.tagOK51_3, Erdos23Certificate90H8Core.tagLabel51_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host51 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags51_4, Erdos23Certificate90H8Core.tagOK51_4, Erdos23Certificate90H8Core.tagLabel51_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host51 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags51_5, Erdos23Certificate90H8Core.tagOK51_5, Erdos23Certificate90H8Core.tagLabel51_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host51 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags51_6, Erdos23Certificate90H8Core.tagOK51_6, Erdos23Certificate90H8Core.tagLabel51_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host51 = 1846178296389076174930944000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host51 tags4 tags5).trans Erdos23Certificate90H8Core.number51_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host51 = 21582950814612633600000000000000000 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host51 tags5).trans Erdos23Certificate90H8Core.number51_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host51 = -2953271143720840607723520000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host51 tags6).trans Erdos23Certificate90H8Core.number51_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host51 = 401928984690189531577746931224576000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host51 tags6).trans Erdos23Certificate90H8Core.number51_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host51 = 222071929710406670087128661096448000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host51 tags6).trans Erdos23Certificate90H8Core.number51_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host51 = -446819744951170189885440000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host51 tags6).trans Erdos23Certificate90H8Core.number51_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host51 = 328955416466907123210240000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host51 tags6).trans Erdos23Certificate90H8Core.number51_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host51 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host51 tags6).trans Erdos23Certificate90H8Core.number51_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host51 = -520835313084374174261760000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host51 tags6).trans Erdos23Certificate90H8Core.number51_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host51 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host51 Erdos23Certificate90H8Core.tags51_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host51 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number51_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host51 = -1047303942244581829334649818076057600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host51 Erdos23Certificate90H8Core.tags51_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host51 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number51_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host51 = -33155566555084979371974361158451200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host51 Erdos23Certificate90H8Core.tags51_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host51 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number51_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host51 = 1436838662904808407606068079042109440 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host51 Erdos23Certificate90H8Core.tags51_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host51 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number51_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host51 = 126836809760086823411810042429952000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host51 Erdos23Certificate90H8Core.tags51_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host51 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number51_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host51 = 16399236551050542686452411428403200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host51 Erdos23Certificate90H8Core.tags51_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host51 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number51_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host51 = -329855539281366877835133452201164800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host51 Erdos23Certificate90H8Core.tags51_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host51 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number51_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host51 = 623701043930624669446239367998935040 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host51 Erdos23Certificate90H8Core.tags51_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host51 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number51_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host51 = 169769921221296328314651268218024960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host51 Erdos23Certificate90H8Core.tags51_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host51 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number51_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host51 = -209611504122720438975436908946022400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host51 Erdos23Certificate90H8Core.tags51_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host51 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number51_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host51 = -145443823984080076510085483180851200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host51 Erdos23Certificate90H8Core.tags51_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host51 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number51_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host51 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host51 = 491770322582166277354135357043040000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost51
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host51 = -263002922993991672583905081058560 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host51).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked52 : score (matrix 8 0x8b) < 0 := by
  have padded : Erdos23Certificate90H8Core.host52 = matrix 8 0x8b :=
    Erdos23Certificate90H8.padded_eq 0x8b Erdos23Certificate90H8Core.padding52 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host52 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host52 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags52_2, Erdos23Certificate90H8Core.tagOK52_2, Erdos23Certificate90H8Core.tagLabel52_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host52 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags52_3, Erdos23Certificate90H8Core.tagOK52_3, Erdos23Certificate90H8Core.tagLabel52_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host52 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags52_4, Erdos23Certificate90H8Core.tagOK52_4, Erdos23Certificate90H8Core.tagLabel52_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host52 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags52_5, Erdos23Certificate90H8Core.tagOK52_5, Erdos23Certificate90H8Core.tagLabel52_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host52 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags52_6, Erdos23Certificate90H8Core.tagOK52_6, Erdos23Certificate90H8Core.tagLabel52_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host52 = -985743199267402748046336000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host52 tags4 tags5).trans Erdos23Certificate90H8Core.number52_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host52 = 176980196679823595520000000000000000 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host52 tags5).trans Erdos23Certificate90H8Core.number52_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host52 = -8254418815164046793748480000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host52 tags6).trans Erdos23Certificate90H8Core.number52_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host52 = 1097849634832526100940800000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host52 tags6).trans Erdos23Certificate90H8Core.number52_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host52 = 1045512182768645068646400000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host52 tags6).trans Erdos23Certificate90H8Core.number52_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host52 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host52 tags6).trans Erdos23Certificate90H8Core.number52_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host52 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host52 tags6).trans Erdos23Certificate90H8Core.number52_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host52 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host52 tags6).trans Erdos23Certificate90H8Core.number52_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host52 = 247074788698525680076800000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host52 tags6).trans Erdos23Certificate90H8Core.number52_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host52 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host52 Erdos23Certificate90H8Core.tags52_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host52 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number52_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host52 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host52 Erdos23Certificate90H8Core.tags52_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host52 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number52_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host52 = 52354025321815256118216850376294400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host52 Erdos23Certificate90H8Core.tags52_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host52 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number52_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host52 = 4436080420778298037800360823786536960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host52 Erdos23Certificate90H8Core.tags52_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host52 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number52_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host52 = 120430850910580160935599598663680000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host52 Erdos23Certificate90H8Core.tags52_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host52 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number52_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host52 = 87239404745409589370427050789529600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host52 Erdos23Certificate90H8Core.tags52_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host52 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number52_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host52 = 5081781273935072259093194773142876160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host52 Erdos23Certificate90H8Core.tags52_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host52 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number52_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host52 = 422744263505810410583165815421337600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host52 Erdos23Certificate90H8Core.tags52_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host52 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number52_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host52 = 20809825649224301976592920601236480 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host52 Erdos23Certificate90H8Core.tags52_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host52 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number52_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host52 = -17781238025443797705588871693209600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host52 Erdos23Certificate90H8Core.tags52_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host52 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number52_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host52 = 481967301130122086719142996489011200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host52 Erdos23Certificate90H8Core.tags52_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host52 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number52_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host52 = -4057496696991673801958400000000000000 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host52 = 44352578355499307824981402138617600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost52
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host52 = -263202137215285853122640284089600 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host52).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked53 : score (matrix 8 0x88b) < 0 := by
  have padded : Erdos23Certificate90H8Core.host53 = matrix 8 0x88b :=
    Erdos23Certificate90H8.padded_eq 0x88b Erdos23Certificate90H8Core.padding53 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host53 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host53 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags53_2, Erdos23Certificate90H8Core.tagOK53_2, Erdos23Certificate90H8Core.tagLabel53_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host53 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags53_3, Erdos23Certificate90H8Core.tagOK53_3, Erdos23Certificate90H8Core.tagLabel53_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host53 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags53_4, Erdos23Certificate90H8Core.tagOK53_4, Erdos23Certificate90H8Core.tagLabel53_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host53 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags53_5, Erdos23Certificate90H8Core.tagOK53_5, Erdos23Certificate90H8Core.tagLabel53_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host53 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags53_6, Erdos23Certificate90H8Core.tagOK53_6, Erdos23Certificate90H8Core.tagLabel53_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host53 = -910567373286555391131648000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host53 tags4 tags5).trans Erdos23Certificate90H8Core.number53_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host53 = -146764065539365908480000000000000000 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host53 tags5).trans Erdos23Certificate90H8Core.number53_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host53 = -4868225514245842721280000000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host53 tags6).trans Erdos23Certificate90H8Core.number53_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host53 = 642183012203112041840640000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host53 tags6).trans Erdos23Certificate90H8Core.number53_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host53 = 603176068343089766891520000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host53 tags6).trans Erdos23Certificate90H8Core.number53_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host53 = -804670525534751997327360000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host53 tags6).trans Erdos23Certificate90H8Core.number53_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host53 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host53 tags6).trans Erdos23Certificate90H8Core.number53_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host53 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host53 tags6).trans Erdos23Certificate90H8Core.number53_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host53 = -3083412896132224434831360000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host53 tags6).trans Erdos23Certificate90H8Core.number53_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host53 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host53 Erdos23Certificate90H8Core.tags53_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host53 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number53_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host53 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host53 Erdos23Certificate90H8Core.tags53_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host53 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number53_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host53 = 117161934866508350282545043885260800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host53 Erdos23Certificate90H8Core.tags53_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host53 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number53_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host53 = -5730178439779608107483377722274037760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host53 Erdos23Certificate90H8Core.tags53_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host53 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number53_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host53 = 115737218330144472899810028265144320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host53 Erdos23Certificate90H8Core.tags53_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host53 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number53_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host53 = 166687745475615629579073283300761600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host53 Erdos23Certificate90H8Core.tags53_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host53 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number53_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host53 = 916979703983743164253218088482816000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host53 Erdos23Certificate90H8Core.tags53_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host53 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number53_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host53 = -1703723535758081360016157043314851840 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host53 Erdos23Certificate90H8Core.tags53_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host53 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number53_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host53 = 205327151939886638593418672667525120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host53 Erdos23Certificate90H8Core.tags53_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host53 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number53_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host53 = -199551221245175478524318783226470400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host53 Erdos23Certificate90H8Core.tags53_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host53 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number53_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host53 = 148344690804458916383836471119052800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host53 Erdos23Certificate90H8Core.tags53_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host53 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number53_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host53 = 16601669716246253019279360000000000000 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host53 = -2070436926186713369047972645355673600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost53
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host53 = -263255515506768118772606450472960 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host53).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked54 : score (matrix 8 0x2088b) < 0 := by
  have padded : Erdos23Certificate90H8Core.host54 = matrix 8 0x2088b :=
    Erdos23Certificate90H8.padded_eq 0x2088b Erdos23Certificate90H8Core.padding54 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host54 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host54 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags54_2, Erdos23Certificate90H8Core.tagOK54_2, Erdos23Certificate90H8Core.tagLabel54_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host54 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags54_3, Erdos23Certificate90H8Core.tagOK54_3, Erdos23Certificate90H8Core.tagLabel54_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host54 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags54_4, Erdos23Certificate90H8Core.tagOK54_4, Erdos23Certificate90H8Core.tagLabel54_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host54 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags54_5, Erdos23Certificate90H8Core.tagOK54_5, Erdos23Certificate90H8Core.tagLabel54_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host54 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags54_6, Erdos23Certificate90H8Core.tagOK54_6, Erdos23Certificate90H8Core.tagLabel54_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host54 = -85919533774139436585984000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host54 tags4 tags5).trans Erdos23Certificate90H8Core.number54_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host54 = -25899540977535160320000000000000000 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host54 tags5).trans Erdos23Certificate90H8Core.number54_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host54 = 6407769739443360874629120000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host54 tags6).trans Erdos23Certificate90H8Core.number54_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host54 = -1428212489859557157127680000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host54 tags6).trans Erdos23Certificate90H8Core.number54_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host54 = 308111686491645221391360000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host54 tags6).trans Erdos23Certificate90H8Core.number54_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host54 = -874074394335546003156480000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host54 tags6).trans Erdos23Certificate90H8Core.number54_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host54 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host54 tags6).trans Erdos23Certificate90H8Core.number54_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host54 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host54 tags6).trans Erdos23Certificate90H8Core.number54_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host54 = -748234922836435660200960000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host54 tags6).trans Erdos23Certificate90H8Core.number54_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host54 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host54 Erdos23Certificate90H8Core.tags54_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host54 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number54_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host54 = -9139589451022136064928299916185600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host54 Erdos23Certificate90H8Core.tags54_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host54 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number54_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host54 = 93183352282912591927377247710412800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host54 Erdos23Certificate90H8Core.tags54_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host54 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number54_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host54 = -2133539025609437971755838871722905600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host54 Erdos23Certificate90H8Core.tags54_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host54 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number54_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host54 = 20987196915075224595735998317117440 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host54 Erdos23Certificate90H8Core.tags54_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host54 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number54_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host54 = 105344084768953948347119500774656000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host54 Erdos23Certificate90H8Core.tags54_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host54 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number54_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host54 = -69310449412449541966237600199946240 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host54 Erdos23Certificate90H8Core.tags54_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host54 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number54_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host54 = -712453255604307815407345132138967040 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host54 Erdos23Certificate90H8Core.tags54_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host54 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number54_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host54 = 30345284075923254173850335990630400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host54 Erdos23Certificate90H8Core.tags54_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host54 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number54_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host54 = -63868628040998193566019321467443200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host54 Erdos23Certificate90H8Core.tags54_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host54 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number54_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host54 = 3027862377767525931568498448793600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host54 Erdos23Certificate90H8Core.tags54_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host54 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number54_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host54 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host54 = -818380517842459528723228424174150400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost54
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host54 = -263141388249963878570068377987840 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host54).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
