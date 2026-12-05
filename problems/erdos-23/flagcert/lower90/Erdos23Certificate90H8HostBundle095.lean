import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreHost095Pairs
import Erdos23Certificate90H8CoreHost095Grams
import Erdos23Certificate90H8WideWindow090
import Erdos23Certificate90H8CoreHost096Pairs
import Erdos23Certificate90H8CoreHost096Grams
import Erdos23Certificate90H8CoreHost097Pairs
import Erdos23Certificate90H8CoreHost097Grams
import Erdos23Certificate90H8CoreHost098Pairs
import Erdos23Certificate90H8CoreHost098Grams
import Erdos23Certificate90H8CoreHost099Pairs
import Erdos23Certificate90H8CoreHost099Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked95 : score (matrix 8 0xc36113) < 0 := by
  have padded : Erdos23Certificate90H8Core.host95 = matrix 8 0xc36113 :=
    Erdos23Certificate90H8.padded_eq 0xc36113 Erdos23Certificate90H8Core.padding95 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host95 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host95 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags95_2, Erdos23Certificate90H8Core.tagOK95_2, Erdos23Certificate90H8Core.tagLabel95_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host95 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags95_3, Erdos23Certificate90H8Core.tagOK95_3, Erdos23Certificate90H8Core.tagLabel95_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host95 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags95_4, Erdos23Certificate90H8Core.tagOK95_4, Erdos23Certificate90H8Core.tagLabel95_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host95 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags95_5, Erdos23Certificate90H8Core.tagOK95_5, Erdos23Certificate90H8Core.tagLabel95_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host95 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags95_6, Erdos23Certificate90H8Core.tagOK95_6, Erdos23Certificate90H8Core.tagLabel95_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host95 = 87697303291728132710400000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host95 tags4 tags5).trans Erdos23Certificate90H8Core.number95_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host95 = 30216131140457687040000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host95 Erdos23Certificate90H8Core.tags95_5 Erdos23Certificate90H8Core.tagOK95_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host95 tags5).trans (hs.trans Erdos23Certificate90H8Core.number95_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host95 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host95 tags6).trans Erdos23Certificate90H8Core.number95_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host95 = -1255919364812683922541839755932672000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host95 tags6).trans Erdos23Certificate90H8Core.number95_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host95 = 409756237732900602593280000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host95 tags6).trans Erdos23Certificate90H8Core.number95_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host95 = 2949872391391354621019862374495232000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host95 tags6).trans Erdos23Certificate90H8Core.number95_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host95 = -78968597317059694970880000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host95 tags6).trans Erdos23Certificate90H8Core.number95_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host95 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host95 tags6).trans Erdos23Certificate90H8Core.number95_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host95 = -707877168309790727592960000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host95 tags6).trans Erdos23Certificate90H8Core.number95_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host95 = 145151860544427557814063458267658240 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host95 Erdos23Certificate90H8Core.tags95_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host95 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number95_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host95 = 221475642004701570918016070686126080 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host95 Erdos23Certificate90H8Core.tags95_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host95 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number95_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host95 = -63394062626376122661172445007052800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host95 Erdos23Certificate90H8Core.tags95_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host95 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number95_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host95 = -1048816357994221888767537295217111040 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host95 Erdos23Certificate90H8Core.tags95_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host95 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number95_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host95 = -490407375871711612745817419601469440 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host95 Erdos23Certificate90H8Core.tags95_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host95 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number95_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host95 = -374652733590923279987417425742131200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host95 Erdos23Certificate90H8Core.tags95_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host95 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number95_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host95 = -497430441715049506822455321274736640 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host95 Erdos23Certificate90H8Core.tags95_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host95 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number95_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host95 = -367649084070205786640125174721126400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host95 Erdos23Certificate90H8Core.tags95_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host95 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number95_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host95 = 290664793141271291490741774932659200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host95 Erdos23Certificate90H8Core.tags95_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host95 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number95_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host95 = 554492407836507127763456742118041600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host95 Erdos23Certificate90H8Core.tags95_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host95 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number95_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host95 = 78134904227737220433490547756236800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host95 Erdos23Certificate90H8Core.tags95_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host95 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number95_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host95 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host95 = 117390597854746435009312008741408000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost95
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host95 = -262917142190295937581860498937600 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host95).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked96 : score (matrix 8 0x1036113) < 0 := by
  have padded : Erdos23Certificate90H8Core.host96 = matrix 8 0x1036113 :=
    Erdos23Certificate90H8.padded_eq 0x1036113 Erdos23Certificate90H8Core.padding96 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host96 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host96 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags96_2, Erdos23Certificate90H8Core.tagOK96_2, Erdos23Certificate90H8Core.tagLabel96_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host96 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags96_3, Erdos23Certificate90H8Core.tagOK96_3, Erdos23Certificate90H8Core.tagLabel96_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host96 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags96_4, Erdos23Certificate90H8Core.tagOK96_4, Erdos23Certificate90H8Core.tagLabel96_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host96 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags96_5, Erdos23Certificate90H8Core.tagOK96_5, Erdos23Certificate90H8Core.tagLabel96_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host96 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags96_6, Erdos23Certificate90H8Core.tagOK96_6, Erdos23Certificate90H8Core.tagLabel96_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host96 = 780585851049136801320960000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host96 tags4 tags5).trans Erdos23Certificate90H8Core.number96_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host96 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host96 Erdos23Certificate90H8Core.tags96_5 Erdos23Certificate90H8Core.tagOK96_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host96 tags5).trans (hs.trans Erdos23Certificate90H8Core.number96_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host96 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host96 tags6).trans Erdos23Certificate90H8Core.number96_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host96 = 28850108909169514580214575546880000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host96 tags6).trans Erdos23Certificate90H8Core.number96_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host96 = 606926606470344561767001633575424000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host96 tags6).trans Erdos23Certificate90H8Core.number96_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host96 = 328930983624316768611840000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host96 tags6).trans Erdos23Certificate90H8Core.number96_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host96 = 3992267430508094942561280000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host96 tags6).trans Erdos23Certificate90H8Core.number96_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host96 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host96 tags6).trans Erdos23Certificate90H8Core.number96_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host96 = -118752122011944250368000000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host96 tags6).trans Erdos23Certificate90H8Core.number96_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host96 = 100442857266142680710992528699822080 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host96 Erdos23Certificate90H8Core.tags96_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host96 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number96_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host96 = -1123587300793313514447548501580011520 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host96 Erdos23Certificate90H8Core.tags96_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host96 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number96_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host96 = -5224435584720132843838369972224000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host96 Erdos23Certificate90H8Core.tags96_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host96 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number96_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host96 = -746294099949442701761826948947804160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host96 Erdos23Certificate90H8Core.tags96_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host96 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number96_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host96 = -140875956145640944723731928879165440 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host96 Erdos23Certificate90H8Core.tags96_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host96 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number96_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host96 = -4929780558342713460820564619980800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host96 Erdos23Certificate90H8Core.tags96_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host96 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number96_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host96 = -943664586480196093493132668288819200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host96 Erdos23Certificate90H8Core.tags96_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host96 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number96_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host96 = -1027347191873869255438928946425487360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host96 Erdos23Certificate90H8Core.tags96_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host96 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number96_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host96 = -99546487784512010333937218169646080 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host96 Erdos23Certificate90H8Core.tags96_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host96 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number96_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host96 = -125762281336759532088931901991936000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host96 Erdos23Certificate90H8Core.tags96_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host96 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number96_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host96 = -296721392486216506040487026412748800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host96 Erdos23Certificate90H8Core.tags96_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host96 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number96_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host96 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host96 = -1205561238565945303402583279306342400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost96
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host96 = -263035743697688851478616772039680 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host96).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked97 : score (matrix 8 0x1236113) < 0 := by
  have padded : Erdos23Certificate90H8Core.host97 = matrix 8 0x1236113 :=
    Erdos23Certificate90H8.padded_eq 0x1236113 Erdos23Certificate90H8Core.padding97 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host97 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host97 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags97_2, Erdos23Certificate90H8Core.tagOK97_2, Erdos23Certificate90H8Core.tagLabel97_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host97 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags97_3, Erdos23Certificate90H8Core.tagOK97_3, Erdos23Certificate90H8Core.tagLabel97_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host97 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags97_4, Erdos23Certificate90H8Core.tagOK97_4, Erdos23Certificate90H8Core.tagLabel97_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host97 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags97_5, Erdos23Certificate90H8Core.tagOK97_5, Erdos23Certificate90H8Core.tagLabel97_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host97 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags97_6, Erdos23Certificate90H8Core.tagOK97_6, Erdos23Certificate90H8Core.tagLabel97_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host97 = -1253222181750464135755776000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host97 tags4 tags5).trans Erdos23Certificate90H8Core.number97_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host97 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host97 Erdos23Certificate90H8Core.tags97_5 Erdos23Certificate90H8Core.tagOK97_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host97 tags5).trans (hs.trans Erdos23Certificate90H8Core.number97_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host97 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host97 tags6).trans Erdos23Certificate90H8Core.number97_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host97 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host97 tags6).trans Erdos23Certificate90H8Core.number97_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host97 = 180748263246108932183040000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host97 tags6).trans Erdos23Certificate90H8Core.number97_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host97 = -507749710171784306688000000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host97 tags6).trans Erdos23Certificate90H8Core.number97_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host97 = 2466254202989986226442240000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host97 tags6).trans Erdos23Certificate90H8Core.number97_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host97 = 542489344632157645422915742162944000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host97 tags6).trans Erdos23Certificate90H8Core.number97_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host97 = 2240880846833251318455220610451456000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host97 tags6).trans Erdos23Certificate90H8Core.number97_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host97 = -34261347790718409577280479551037440 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host97 Erdos23Certificate90H8Core.tags97_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host97 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number97_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host97 = -1797372213788115451703926718739118080 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host97 Erdos23Certificate90H8Core.tags97_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host97 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number97_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host97 = -12113792423442835448040187055308800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host97 Erdos23Certificate90H8Core.tags97_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host97 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number97_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host97 = -12936696632163568181237300819435520 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host97 Erdos23Certificate90H8Core.tags97_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host97 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number97_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host97 = 133249827362025552330412605654650880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host97 Erdos23Certificate90H8Core.tags97_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host97 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number97_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host97 = -3999888704306764040857634297548800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host97 Erdos23Certificate90H8Core.tags97_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host97 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number97_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host97 = 288866535760053045177956181136281600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host97 Erdos23Certificate90H8Core.tags97_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host97 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number97_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host97 = -696500428576325621850096874907996160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host97 Erdos23Certificate90H8Core.tags97_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host97 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number97_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host97 = -672904906725007661849633647656960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host97 Erdos23Certificate90H8Core.tags97_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host97 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number97_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host97 = -55189619353123127443673938973491200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host97 Erdos23Certificate90H8Core.tags97_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host97 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number97_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host97 = -132673597640263121372623788834816000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host97 Erdos23Certificate90H8Core.tags97_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host97 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number97_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host97 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host97 = -1346059535546694820725465160619635200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost97
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host97 = -262896460544450437042578040711680 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host97).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked98 : score (matrix 8 0x1836113) < 0 := by
  have padded : Erdos23Certificate90H8Core.host98 = matrix 8 0x1836113 :=
    Erdos23Certificate90H8.padded_eq 0x1836113 Erdos23Certificate90H8Core.padding98 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host98 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host98 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags98_2, Erdos23Certificate90H8Core.tagOK98_2, Erdos23Certificate90H8Core.tagLabel98_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host98 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags98_3, Erdos23Certificate90H8Core.tagOK98_3, Erdos23Certificate90H8Core.tagLabel98_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host98 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags98_4, Erdos23Certificate90H8Core.tagOK98_4, Erdos23Certificate90H8Core.tagLabel98_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host98 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags98_5, Erdos23Certificate90H8Core.tagOK98_5, Erdos23Certificate90H8Core.tagLabel98_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host98 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags98_6, Erdos23Certificate90H8Core.tagOK98_6, Erdos23Certificate90H8Core.tagLabel98_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host98 = 220986556100864244117504000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host98 tags4 tags5).trans Erdos23Certificate90H8Core.number98_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host98 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host98 Erdos23Certificate90H8Core.tags98_5 Erdos23Certificate90H8Core.tagOK98_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host98 tags5).trans (hs.trans Erdos23Certificate90H8Core.number98_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host98 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host98 tags6).trans Erdos23Certificate90H8Core.number98_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host98 = -171847193797697449489920000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host98 tags6).trans Erdos23Certificate90H8Core.number98_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host98 = 126307684026367967692800000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host98 tags6).trans Erdos23Certificate90H8Core.number98_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host98 = 1481952704281900928985600000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host98 tags6).trans Erdos23Certificate90H8Core.number98_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host98 = -516736618923963789711360000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host98 tags6).trans Erdos23Certificate90H8Core.number98_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host98 = 397752536304243250099200000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host98 tags6).trans Erdos23Certificate90H8Core.number98_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host98 = -459672878947674460400640000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host98 tags6).trans Erdos23Certificate90H8Core.number98_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host98 = 77497949563113767425180575582320640 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host98 Erdos23Certificate90H8Core.tags98_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host98 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number98_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host98 = -430329172210995525691926587491031040 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host98 Erdos23Certificate90H8Core.tags98_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host98 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number98_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host98 = -38167389991326015503560242855936000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host98 Erdos23Certificate90H8Core.tags98_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host98 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number98_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host98 = -179218388159965102507822728948510720 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host98 Erdos23Certificate90H8Core.tags98_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host98 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number98_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host98 = -298739269973014592752908364482293760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host98 Erdos23Certificate90H8Core.tags98_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host98 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number98_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host98 = -56985694772520944645417903926579200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host98 Erdos23Certificate90H8Core.tags98_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host98 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number98_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host98 = 198687196036611336489426941816401920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host98 Erdos23Certificate90H8Core.tags98_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host98 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number98_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host98 = 280105939294184708837154609354915840 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host98 Erdos23Certificate90H8Core.tags98_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host98 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number98_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host98 = -8634067373262235435863159579924480 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host98 Erdos23Certificate90H8Core.tags98_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host98 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number98_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host98 = 51397041900141489426708268121702400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host98 Erdos23Certificate90H8Core.tags98_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host98 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number98_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host98 = -51254589420124107510741413643878400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host98 Erdos23Certificate90H8Core.tags98_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host98 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number98_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host98 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host98 = -623365323815781426662742533914771200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost98
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host98 = -262979878897957239328539967584000 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host98).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked99 : score (matrix 8 0x3036113) < 0 := by
  have padded : Erdos23Certificate90H8Core.host99 = matrix 8 0x3036113 :=
    Erdos23Certificate90H8.padded_eq 0x3036113 Erdos23Certificate90H8Core.padding99 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host99 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host99 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags99_2, Erdos23Certificate90H8Core.tagOK99_2, Erdos23Certificate90H8Core.tagLabel99_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host99 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags99_3, Erdos23Certificate90H8Core.tagOK99_3, Erdos23Certificate90H8Core.tagLabel99_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host99 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags99_4, Erdos23Certificate90H8Core.tagOK99_4, Erdos23Certificate90H8Core.tagLabel99_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host99 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags99_5, Erdos23Certificate90H8Core.tagOK99_5, Erdos23Certificate90H8Core.tagLabel99_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host99 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags99_6, Erdos23Certificate90H8Core.tagOK99_6, Erdos23Certificate90H8Core.tagLabel99_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host99 = -377703317432278154870784000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host99 tags4 tags5).trans Erdos23Certificate90H8Core.number99_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host99 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host99 Erdos23Certificate90H8Core.tags99_5 Erdos23Certificate90H8Core.tagOK99_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host99 tags5).trans (hs.trans Erdos23Certificate90H8Core.number99_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host99 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host99 tags6).trans Erdos23Certificate90H8Core.number99_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host99 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host99 tags6).trans Erdos23Certificate90H8Core.number99_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host99 = 375853740413996950370837239320576000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host99 tags6).trans Erdos23Certificate90H8Core.number99_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host99 = 1243443816158791136440320000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host99 tags6).trans Erdos23Certificate90H8Core.number99_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host99 = 6094360747371711294627840000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host99 tags6).trans Erdos23Certificate90H8Core.number99_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host99 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host99 tags6).trans Erdos23Certificate90H8Core.number99_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host99 = -559019844700174887321600000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host99 tags6).trans Erdos23Certificate90H8Core.number99_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host99 = -350392407362699404725296913994629120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host99 Erdos23Certificate90H8Core.tags99_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host99 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number99_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host99 = -2950240914830231856877731102107320320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host99 Erdos23Certificate90H8Core.tags99_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host99 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number99_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host99 = -3978991404172890766008008736768000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host99 Erdos23Certificate90H8Core.tags99_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host99 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number99_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host99 = -1378035743813320812734987768556011520 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host99 Erdos23Certificate90H8Core.tags99_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host99 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number99_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host99 = -489826759777271128741862655428198400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host99 Erdos23Certificate90H8Core.tags99_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host99 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number99_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host99 = -83203432162698569683875909669273600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host99 Erdos23Certificate90H8Core.tags99_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host99 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number99_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host99 = -166048286880091028459572002391326720 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host99 Erdos23Certificate90H8Core.tags99_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host99 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number99_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host99 = -2259080065944296562405039532577095680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host99 Erdos23Certificate90H8Core.tags99_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host99 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number99_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host99 = 33599609363319707820377339124019200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host99 Erdos23Certificate90H8Core.tags99_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host99 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number99_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host99 = 45907478904945964120181799647846400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host99 Erdos23Certificate90H8Core.tags99_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host99 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number99_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host99 = -328304915632060254036491538412339200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host99 Erdos23Certificate90H8Core.tags99_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host99 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number99_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host99 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host99 = 1152407241488153766158395337338214400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost99
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host99 = -262046238376731085297716442306560 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host99).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
