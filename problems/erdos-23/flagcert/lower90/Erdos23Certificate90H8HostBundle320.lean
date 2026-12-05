import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreHost320Pairs
import Erdos23Certificate90H8CoreHost320Grams
import Erdos23Certificate90H8WideWindow315
import Erdos23Certificate90H8CoreHost321Pairs
import Erdos23Certificate90H8CoreHost321Grams
import Erdos23Certificate90H8CoreHost322Pairs
import Erdos23Certificate90H8CoreHost322Grams
import Erdos23Certificate90H8CoreHost323Pairs
import Erdos23Certificate90H8CoreHost323Grams
import Erdos23Certificate90H8CoreHost324Pairs
import Erdos23Certificate90H8CoreHost324Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked320 : score (matrix 8 0x209b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host320 = matrix 8 0x209b3 :=
    Erdos23Certificate90H8.padded_eq 0x209b3 Erdos23Certificate90H8Core.padding320 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host320 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host320 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags320_2, Erdos23Certificate90H8Core.tagOK320_2, Erdos23Certificate90H8Core.tagLabel320_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host320 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags320_3, Erdos23Certificate90H8Core.tagOK320_3, Erdos23Certificate90H8Core.tagLabel320_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host320 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags320_4, Erdos23Certificate90H8Core.tagOK320_4, Erdos23Certificate90H8Core.tagLabel320_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host320 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags320_5, Erdos23Certificate90H8Core.tagOK320_5, Erdos23Certificate90H8Core.tagLabel320_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host320 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags320_6, Erdos23Certificate90H8Core.tagOK320_6, Erdos23Certificate90H8Core.tagLabel320_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host320 = 696868029352218659088384000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host320 tags4 tags5).trans Erdos23Certificate90H8Core.number320_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host320 = -302161311404576870400000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host320 Erdos23Certificate90H8Core.tags320_5 Erdos23Certificate90H8Core.tagOK320_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host320 tags5).trans (hs.trans Erdos23Certificate90H8Core.number320_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host320 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host320 tags6).trans Erdos23Certificate90H8Core.number320_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host320 = -1504274616655582733660160000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host320 tags6).trans Erdos23Certificate90H8Core.number320_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host320 = 241645281166471240396800000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host320 tags6).trans Erdos23Certificate90H8Core.number320_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host320 = -451236736235201315920848571926528000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host320 tags6).trans Erdos23Certificate90H8Core.number320_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host320 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host320 tags6).trans Erdos23Certificate90H8Core.number320_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host320 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host320 tags6).trans Erdos23Certificate90H8Core.number320_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host320 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host320 tags6).trans Erdos23Certificate90H8Core.number320_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host320 = 369689996490896834491441069751408640 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host320 Erdos23Certificate90H8Core.tags320_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host320 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number320_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host320 = 401236382030550863335256139667660800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host320 Erdos23Certificate90H8Core.tags320_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host320 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number320_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host320 = 4424316617718165437541448217395200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host320 Erdos23Certificate90H8Core.tags320_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host320 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number320_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host320 = 631573634087276682188300068406845440 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host320 Erdos23Certificate90H8Core.tags320_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host320 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number320_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host320 = -137190159991762048395148850772295680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host320 Erdos23Certificate90H8Core.tags320_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host320 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number320_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host320 = -62960186077399148648953655851315200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host320 Erdos23Certificate90H8Core.tags320_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host320 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number320_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host320 = 1288811370383471005376619996891095040 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host320 Erdos23Certificate90H8Core.tags320_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host320 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number320_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host320 = -1475814643854625030082767323047608320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host320 Erdos23Certificate90H8Core.tags320_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host320 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number320_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host320 = -56494822048020962821635172457886720 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host320 Erdos23Certificate90H8Core.tags320_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host320 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number320_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host320 = 144105515780078997828095083605964800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host320 Erdos23Certificate90H8Core.tags320_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host320 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number320_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host320 = 399754939802140468207124051587891200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host320 Erdos23Certificate90H8Core.tags320_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host320 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number320_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host320 = -3001071720844148402626560000000000000 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host320 = 2812831290147218625244978746053356800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost320
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host320 = -263441253274970961532969874016000 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host320).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked321 : score (matrix 8 0x40209b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host321 = matrix 8 0x40209b3 :=
    Erdos23Certificate90H8.padded_eq 0x40209b3 Erdos23Certificate90H8Core.padding321 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host321 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host321 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags321_2, Erdos23Certificate90H8Core.tagOK321_2, Erdos23Certificate90H8Core.tagLabel321_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host321 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags321_3, Erdos23Certificate90H8Core.tagOK321_3, Erdos23Certificate90H8Core.tagLabel321_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host321 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags321_4, Erdos23Certificate90H8Core.tagOK321_4, Erdos23Certificate90H8Core.tagLabel321_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host321 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags321_5, Erdos23Certificate90H8Core.tagOK321_5, Erdos23Certificate90H8Core.tagLabel321_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host321 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags321_6, Erdos23Certificate90H8Core.tagOK321_6, Erdos23Certificate90H8Core.tagLabel321_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host321 = 1256793889325563480421376000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host321 tags4 tags5).trans Erdos23Certificate90H8Core.number321_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host321 = 4316590162922526720000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host321 Erdos23Certificate90H8Core.tags321_5 Erdos23Certificate90H8Core.tagOK321_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host321 tags5).trans (hs.trans Erdos23Certificate90H8Core.number321_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host321 = -1292768301123834881955840000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host321 tags6).trans Erdos23Certificate90H8Core.number321_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host321 = 217896079016529358504293995937792000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host321 tags6).trans Erdos23Certificate90H8Core.number321_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host321 = -13216615681459050685440000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host321 tags6).trans Erdos23Certificate90H8Core.number321_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host321 = 455856595493106658999388322120192000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host321 tags6).trans Erdos23Certificate90H8Core.number321_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host321 = 75128019298702556820480000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host321 tags6).trans Erdos23Certificate90H8Core.number321_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host321 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host321 tags6).trans Erdos23Certificate90H8Core.number321_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host321 = 411885918069614796487680000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host321 tags6).trans Erdos23Certificate90H8Core.number321_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host321 = 323627260364907907257321067049287680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host321 Erdos23Certificate90H8Core.tags321_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host321 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number321_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host321 = -365690514696299572756445674699253760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host321 Erdos23Certificate90H8Core.tags321_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host321 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number321_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host321 = -1344237352460849082452400827596800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host321 Erdos23Certificate90H8Core.tags321_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host321 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number321_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host321 = -190658066431920386282853918367334400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host321 Erdos23Certificate90H8Core.tags321_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host321 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number321_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host321 = -394577183972153311417708271101071360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host321 Erdos23Certificate90H8Core.tags321_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host321 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number321_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host321 = -273654622456679805805828215300556800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host321 Erdos23Certificate90H8Core.tags321_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host321 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number321_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host321 = 530097476192894062313958214074101760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host321 Erdos23Certificate90H8Core.tags321_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host321 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number321_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host321 = -827347109759002052173422494297395200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host321 Erdos23Certificate90H8Core.tags321_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host321 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number321_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host321 = -67918450788046626306853022063308800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host321 Erdos23Certificate90H8Core.tags321_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host321 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number321_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host321 = 153406166907144582209905846775193600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host321 Erdos23Certificate90H8Core.tags321_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host321 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number321_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host321 = -317760432944137010656353214444339200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host321 Erdos23Certificate90H8Core.tags321_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host321 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number321_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host321 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host321 = 315664864622184316797090706476441600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost321
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host321 = -262675752423300591703058667847680 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host321).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked322 : score (matrix 8 0x1009b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host322 = matrix 8 0x1009b3 :=
    Erdos23Certificate90H8.padded_eq 0x1009b3 Erdos23Certificate90H8Core.padding322 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host322 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host322 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags322_2, Erdos23Certificate90H8Core.tagOK322_2, Erdos23Certificate90H8Core.tagLabel322_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host322 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags322_3, Erdos23Certificate90H8Core.tagOK322_3, Erdos23Certificate90H8Core.tagLabel322_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host322 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags322_4, Erdos23Certificate90H8Core.tagOK322_4, Erdos23Certificate90H8Core.tagLabel322_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host322 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags322_5, Erdos23Certificate90H8Core.tagOK322_5, Erdos23Certificate90H8Core.tagLabel322_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host322 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags322_6, Erdos23Certificate90H8Core.tagOK322_6, Erdos23Certificate90H8Core.tagLabel322_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host322 = 1794260350022423133312000000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host322 tags4 tags5).trans Erdos23Certificate90H8Core.number322_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host322 = 21582950814612633600000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host322 Erdos23Certificate90H8Core.tags322_5 Erdos23Certificate90H8Core.tagOK322_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host322 tags5).trans (hs.trans Erdos23Certificate90H8Core.number322_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host322 = -1384701936492127592908800000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host322 tags6).trans Erdos23Certificate90H8Core.number322_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host322 = -2495893356672009350093724331459584000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host322 tags6).trans Erdos23Certificate90H8Core.number322_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host322 = 141082173175566395834780557031424000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host322 tags6).trans Erdos23Certificate90H8Core.number322_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host322 = 33261396787953992651745108994560000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host322 tags6).trans Erdos23Certificate90H8Core.number322_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host322 = -295019628650488240773120000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host322 tags6).trans Erdos23Certificate90H8Core.number322_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host322 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host322 tags6).trans Erdos23Certificate90H8Core.number322_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host322 = 458696908367571337390080000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host322 tags6).trans Erdos23Certificate90H8Core.number322_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host322 = 615426166556075965115011642156892160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host322 Erdos23Certificate90H8Core.tags322_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host322 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number322_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host322 = 629563703786820180495333726892462080 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host322 Erdos23Certificate90H8Core.tags322_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host322 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number322_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host322 = -14833530004235333568093389478297600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host322 Erdos23Certificate90H8Core.tags322_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host322 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number322_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host322 = -120802627668845723744054765883617280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host322 Erdos23Certificate90H8Core.tags322_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host322 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number322_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host322 = 178952395422453467064932550927421440 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host322 Erdos23Certificate90H8Core.tags322_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host322 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number322_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host322 = -83040554266998047637796169183692800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host322 Erdos23Certificate90H8Core.tags322_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host322 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number322_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host322 = 1075068631957358552322302585175490560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host322 Erdos23Certificate90H8Core.tags322_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host322 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number322_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host322 = 307917785810368095979966266351329280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host322 Erdos23Certificate90H8Core.tags322_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host322 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number322_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host322 = 76071238331318046427128443075082240 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host322 Erdos23Certificate90H8Core.tags322_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host322 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number322_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host322 = 121200917835563677651127442517555200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host322 Erdos23Certificate90H8Core.tags322_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host322 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number322_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host322 = -190916746571940562820799950399078400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host322 Erdos23Certificate90H8Core.tags322_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host322 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number322_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host322 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host322 = -868139115975923539540476599329075200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost322
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host322 = -262877434482913242456882611128320 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host322).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked323 : score (matrix 8 0x41009b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host323 = matrix 8 0x41009b3 :=
    Erdos23Certificate90H8.padded_eq 0x41009b3 Erdos23Certificate90H8Core.padding323 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host323 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host323 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags323_2, Erdos23Certificate90H8Core.tagOK323_2, Erdos23Certificate90H8Core.tagLabel323_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host323 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags323_3, Erdos23Certificate90H8Core.tagOK323_3, Erdos23Certificate90H8Core.tagLabel323_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host323 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags323_4, Erdos23Certificate90H8Core.tagOK323_4, Erdos23Certificate90H8Core.tagLabel323_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host323 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags323_5, Erdos23Certificate90H8Core.tagOK323_5, Erdos23Certificate90H8Core.tagLabel323_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host323 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags323_6, Erdos23Certificate90H8Core.tagOK323_6, Erdos23Certificate90H8Core.tagLabel323_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host323 = 910361053706437575373824000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host323 tags4 tags5).trans Erdos23Certificate90H8Core.number323_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host323 = -34532721303380213760000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host323 Erdos23Certificate90H8Core.tags323_5 Erdos23Certificate90H8Core.tagOK323_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host323 tags5).trans (hs.trans Erdos23Certificate90H8Core.number323_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host323 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host323 tags6).trans Erdos23Certificate90H8Core.number323_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host323 = -506392693857991265880360514351104000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host323 tags6).trans Erdos23Certificate90H8Core.number323_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host323 = -3004102256241841680984577146625536000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host323 tags6).trans Erdos23Certificate90H8Core.number323_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host323 = 2966137704882346338670849535738880000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host323 tags6).trans Erdos23Certificate90H8Core.number323_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host323 = -770530836824891329904640000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host323 tags6).trans Erdos23Certificate90H8Core.number323_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host323 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host323 tags6).trans Erdos23Certificate90H8Core.number323_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host323 = -327075424215258082129920000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host323 tags6).trans Erdos23Certificate90H8Core.number323_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host323 = 643255793744158790630154609531586560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host323 Erdos23Certificate90H8Core.tags323_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host323 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number323_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host323 = -22971184826150973704982137344512000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host323 Erdos23Certificate90H8Core.tags323_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host323 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number323_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host323 = 39427355659078151708960057868288000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host323 Erdos23Certificate90H8Core.tags323_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host323 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number323_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host323 = 2008361051221018427282318277916016640 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host323 Erdos23Certificate90H8Core.tags323_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host323 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number323_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host323 = 536499687433992155398535409552384000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host323 Erdos23Certificate90H8Core.tags323_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host323 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number323_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host323 = -1755919361001752132203964243404800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host323 Erdos23Certificate90H8Core.tags323_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host323 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number323_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host323 = 1066235736896651286307911442347048960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host323 Erdos23Certificate90H8Core.tags323_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host323 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number323_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host323 = 367863086868194574205243404414566400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host323 Erdos23Certificate90H8Core.tags323_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host323 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number323_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host323 = -151139965406590520905208152421560320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host323 Erdos23Certificate90H8Core.tags323_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host323 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number323_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host323 = -133379916925667400349665142341888000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host323 Erdos23Certificate90H8Core.tags323_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host323 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number323_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host323 = -939880443465386529235950419627212800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host323 Erdos23Certificate90H8Core.tags323_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host323 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number323_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host323 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host323 = -2646643200092956953447017282110425600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost323
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host323 = -263092109239402856728021696872960 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host323).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked324 : score (matrix 8 0x81009b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host324 = matrix 8 0x81009b3 :=
    Erdos23Certificate90H8.padded_eq 0x81009b3 Erdos23Certificate90H8Core.padding324 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host324 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host324 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags324_2, Erdos23Certificate90H8Core.tagOK324_2, Erdos23Certificate90H8Core.tagLabel324_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host324 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags324_3, Erdos23Certificate90H8Core.tagOK324_3, Erdos23Certificate90H8Core.tagLabel324_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host324 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags324_4, Erdos23Certificate90H8Core.tagOK324_4, Erdos23Certificate90H8Core.tagLabel324_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host324 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags324_5, Erdos23Certificate90H8Core.tagOK324_5, Erdos23Certificate90H8Core.tagLabel324_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host324 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags324_6, Erdos23Certificate90H8Core.tagOK324_6, Erdos23Certificate90H8Core.tagLabel324_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host324 = -405118986528309589122048000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host324 tags4 tags5).trans Erdos23Certificate90H8Core.number324_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host324 = 38849311466302740480000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host324 Erdos23Certificate90H8Core.tags324_5 Erdos23Certificate90H8Core.tagOK324_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host324 tags5).trans (hs.trans Erdos23Certificate90H8Core.number324_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host324 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host324 tags6).trans Erdos23Certificate90H8Core.number324_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host324 = -180999888133880768269399997612544000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host324 tags6).trans Erdos23Certificate90H8Core.number324_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host324 = -3004034832303711075717798535732224000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host324 tags6).trans Erdos23Certificate90H8Core.number324_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host324 = 2201307432123395358408170794655232000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host324 tags6).trans Erdos23Certificate90H8Core.number324_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host324 = -680006256691599265258244289351168000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host324 tags6).trans Erdos23Certificate90H8Core.number324_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host324 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host324 tags6).trans Erdos23Certificate90H8Core.number324_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host324 = -307843854499958822115840000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host324 tags6).trans Erdos23Certificate90H8Core.number324_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host324 = 530568950358863128244679968225771520 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host324 Erdos23Certificate90H8Core.tags324_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host324 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number324_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host324 = 557733708964512501585638752365373440 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host324 Erdos23Certificate90H8Core.tags324_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host324 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number324_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host324 = -38535090183726117259473359939174400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host324 Erdos23Certificate90H8Core.tags324_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host324 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number324_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host324 = 157874738600095214337598709899653120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host324 Erdos23Certificate90H8Core.tags324_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host324 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number324_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host324 = -291270321994277116630108059913912320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host324 Erdos23Certificate90H8Core.tags324_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host324 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number324_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host324 = -9432516993143222507424782581094400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host324 Erdos23Certificate90H8Core.tags324_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host324 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number324_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host324 = -129776659790287762736438544966942720 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host324 Erdos23Certificate90H8Core.tags324_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host324 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number324_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host324 = 724194100995381252633206906962145280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host324 Erdos23Certificate90H8Core.tags324_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host324 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number324_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host324 = -62524736536012392125141085876940800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host324 Erdos23Certificate90H8Core.tags324_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host324 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number324_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host324 = 210463351924010998177819168252876800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host324 Erdos23Certificate90H8Core.tags324_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host324 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number324_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host324 = 91799349101856825229435312019865600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host324 Erdos23Certificate90H8Core.tags324_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host324 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number324_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host324 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host324 = 152244442854907728324789561515251200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost324
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host324 = -444507757265580384320577482077831680 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host324).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
