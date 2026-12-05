import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreHost405Pairs
import Erdos23Certificate90H8CoreHost405Grams
import Erdos23Certificate90H8WideWindow405
import Erdos23Certificate90H8CoreHost406Pairs
import Erdos23Certificate90H8CoreHost406Grams
import Erdos23Certificate90H8CoreHost407Pairs
import Erdos23Certificate90H8CoreHost407Grams
import Erdos23Certificate90H8CoreHost408Pairs
import Erdos23Certificate90H8CoreHost408Grams
import Erdos23Certificate90H8CoreHost409Pairs
import Erdos23Certificate90H8CoreHost409Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked405 : score (matrix 8 0xcce5b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host405 = matrix 8 0xcce5b3 :=
    Erdos23Certificate90H8.padded_eq 0xcce5b3 Erdos23Certificate90H8Core.padding405 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host405 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host405 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags405_2, Erdos23Certificate90H8Core.tagOK405_2, Erdos23Certificate90H8Core.tagLabel405_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host405 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags405_3, Erdos23Certificate90H8Core.tagOK405_3, Erdos23Certificate90H8Core.tagLabel405_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host405 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags405_4, Erdos23Certificate90H8Core.tagOK405_4, Erdos23Certificate90H8Core.tagLabel405_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host405 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags405_5, Erdos23Certificate90H8Core.tagOK405_5, Erdos23Certificate90H8Core.tagLabel405_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host405 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags405_6, Erdos23Certificate90H8Core.tagOK405_6, Erdos23Certificate90H8Core.tagLabel405_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host405 = -3213407357559179764752384000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host405 tags4 tags5).trans Erdos23Certificate90H8Core.number405_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host405 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host405 Erdos23Certificate90H8Core.tags405_5 Erdos23Certificate90H8Core.tagOK405_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host405 tags5).trans (hs.trans Erdos23Certificate90H8Core.number405_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host405 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host405 tags6).trans Erdos23Certificate90H8Core.number405_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host405 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host405 tags6).trans Erdos23Certificate90H8Core.number405_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host405 = 0 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host405 tags6).trans Erdos23Certificate90H8Core.number405_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host405 = 865209910804492086025363848821760000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host405 tags6).trans Erdos23Certificate90H8Core.number405_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host405 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host405 tags6).trans Erdos23Certificate90H8Core.number405_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host405 = 61315293422652944671154936397312000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host405 tags6).trans Erdos23Certificate90H8Core.number405_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host405 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host405 tags6).trans Erdos23Certificate90H8Core.number405_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host405 = 4118891988581483164616154317085388800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host405 Erdos23Certificate90H8Core.tags405_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host405 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number405_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host405 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host405 Erdos23Certificate90H8Core.tags405_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host405 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number405_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host405 = -304523783342544450477207528013824000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host405 Erdos23Certificate90H8Core.tags405_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host405 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number405_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host405 = 1609537181285680707729257160829931520 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host405 Erdos23Certificate90H8Core.tags405_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host405 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number405_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host405 = 412683931640154610801828901118320640 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host405 Erdos23Certificate90H8Core.tags405_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host405 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number405_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host405 = -246377659025817590774721487208755200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host405 Erdos23Certificate90H8Core.tags405_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host405 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number405_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host405 = 846892993701766758846140579586048000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host405 Erdos23Certificate90H8Core.tags405_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host405 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number405_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host405 = 381665162586442588198827817299148800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host405 Erdos23Certificate90H8Core.tags405_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host405 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number405_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host405 = 29973005023241670300339192831513600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host405 Erdos23Certificate90H8Core.tags405_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host405 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number405_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host405 = 233287269355360769907883763482675200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host405 Erdos23Certificate90H8Core.tags405_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host405 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number405_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host405 = -163976953546087313739643906759065600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host405 Erdos23Certificate90H8Core.tags405_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host405 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number405_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host405 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host405 = -4631433087247009413769779603637075200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost405
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host405 = -262104319363232416786008166621440 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host405).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked406 : score (matrix 8 0x12ce5b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host406 = matrix 8 0x12ce5b3 :=
    Erdos23Certificate90H8.padded_eq 0x12ce5b3 Erdos23Certificate90H8Core.padding406 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host406 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host406 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags406_2, Erdos23Certificate90H8Core.tagOK406_2, Erdos23Certificate90H8Core.tagLabel406_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host406 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags406_3, Erdos23Certificate90H8Core.tagOK406_3, Erdos23Certificate90H8Core.tagLabel406_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host406 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags406_4, Erdos23Certificate90H8Core.tagOK406_4, Erdos23Certificate90H8Core.tagLabel406_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host406 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags406_5, Erdos23Certificate90H8Core.tagOK406_5, Erdos23Certificate90H8Core.tagLabel406_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host406 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags406_6, Erdos23Certificate90H8Core.tagOK406_6, Erdos23Certificate90H8Core.tagLabel406_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host406 = -4094779298943536927539200000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host406 tags4 tags5).trans Erdos23Certificate90H8Core.number406_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host406 = -4316590162922526720000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host406 Erdos23Certificate90H8Core.tags406_5 Erdos23Certificate90H8Core.tagOK406_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host406 tags5).trans (hs.trans Erdos23Certificate90H8Core.number406_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host406 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host406 tags6).trans Erdos23Certificate90H8Core.number406_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host406 = -18059940192944210964480000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host406 tags6).trans Erdos23Certificate90H8Core.number406_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host406 = 0 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host406 tags6).trans Erdos23Certificate90H8Core.number406_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host406 = 6173033353825455568281600000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host406 tags6).trans Erdos23Certificate90H8Core.number406_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host406 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host406 tags6).trans Erdos23Certificate90H8Core.number406_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host406 = -4919242817896288455088732566666240000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host406 tags6).trans Erdos23Certificate90H8Core.number406_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host406 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host406 tags6).trans Erdos23Certificate90H8Core.number406_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host406 = -1049480646696789175862688934946488320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host406 Erdos23Certificate90H8Core.tags406_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host406 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number406_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host406 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host406 Erdos23Certificate90H8Core.tags406_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host406 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number406_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host406 = -46628724912421311162527234634547200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host406 Erdos23Certificate90H8Core.tags406_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host406 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number406_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host406 = 1961941027623420564409277596312166400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host406 Erdos23Certificate90H8Core.tags406_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host406 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number406_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host406 = -237488398211967599868975571484344320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host406 Erdos23Certificate90H8Core.tags406_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host406 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number406_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host406 = 82028305143708121792804237074432000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host406 Erdos23Certificate90H8Core.tags406_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host406 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number406_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host406 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host406 Erdos23Certificate90H8Core.tags406_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host406 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number406_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host406 = 1442450374336988148895017061279334400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host406 Erdos23Certificate90H8Core.tags406_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host406 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number406_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host406 = 390788588539715733944821655694581760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host406 Erdos23Certificate90H8Core.tags406_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host406 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number406_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host406 = 42829065810075092672823354328780800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host406 Erdos23Certificate90H8Core.tags406_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host406 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number406_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host406 = 113978100612822730108468856664883200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host406 Erdos23Certificate90H8Core.tags406_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host406 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number406_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host406 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host406 = 162685636353575273798920105835328000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost406
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host406 = -261964771108973302871440542113280 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host406).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked407 : score (matrix 8 0x32ce5b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host407 = matrix 8 0x32ce5b3 :=
    Erdos23Certificate90H8.padded_eq 0x32ce5b3 Erdos23Certificate90H8Core.padding407 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host407 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host407 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags407_2, Erdos23Certificate90H8Core.tagOK407_2, Erdos23Certificate90H8Core.tagLabel407_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host407 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags407_3, Erdos23Certificate90H8Core.tagOK407_3, Erdos23Certificate90H8Core.tagLabel407_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host407 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags407_4, Erdos23Certificate90H8Core.tagOK407_4, Erdos23Certificate90H8Core.tagLabel407_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host407 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags407_5, Erdos23Certificate90H8Core.tagOK407_5, Erdos23Certificate90H8Core.tagLabel407_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host407 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags407_6, Erdos23Certificate90H8Core.tagOK407_6, Erdos23Certificate90H8Core.tagLabel407_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host407 = -4825989888040597093171200000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host407 tags4 tags5).trans Erdos23Certificate90H8Core.number407_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host407 = -12949770488767580160000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host407 Erdos23Certificate90H8Core.tags407_5 Erdos23Certificate90H8Core.tagOK407_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host407 tags5).trans (hs.trans Erdos23Certificate90H8Core.number407_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host407 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host407 tags6).trans Erdos23Certificate90H8Core.number407_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host407 = -120434499645230311833600000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host407 tags6).trans Erdos23Certificate90H8Core.number407_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host407 = 0 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host407 tags6).trans Erdos23Certificate90H8Core.number407_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host407 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host407 tags6).trans Erdos23Certificate90H8Core.number407_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host407 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host407 tags6).trans Erdos23Certificate90H8Core.number407_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host407 = -6721929158322183903888939900702720000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host407 tags6).trans Erdos23Certificate90H8Core.number407_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host407 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host407 tags6).trans Erdos23Certificate90H8Core.number407_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host407 = -3692470874371035788529323155427328000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host407 Erdos23Certificate90H8Core.tags407_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host407 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number407_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host407 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host407 Erdos23Certificate90H8Core.tags407_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host407 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number407_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host407 = -103041300482672720307976488960000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host407 Erdos23Certificate90H8Core.tags407_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host407 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number407_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host407 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host407 Erdos23Certificate90H8Core.tags407_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host407 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number407_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host407 = 8998427437845386430153015620899430400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host407 Erdos23Certificate90H8Core.tags407_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host407 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number407_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host407 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host407 Erdos23Certificate90H8Core.tags407_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host407 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number407_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host407 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host407 Erdos23Certificate90H8Core.tags407_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host407 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number407_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host407 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host407 Erdos23Certificate90H8Core.tags407_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host407 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number407_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host407 = 979431565219040656611815749853184000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host407 Erdos23Certificate90H8Core.tags407_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host407 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number407_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host407 = 91820018083941669017828696652288000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host407 Erdos23Certificate90H8Core.tags407_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host407 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number407_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host407 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host407 Erdos23Certificate90H8Core.tags407_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host407 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number407_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host407 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host407 = 5297799628686814775482372652750976000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost407
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host407 = -109336841515303866626006824934169600 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host407).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked408 : score (matrix 8 0x4cce5b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host408 = matrix 8 0x4cce5b3 :=
    Erdos23Certificate90H8.padded_eq 0x4cce5b3 Erdos23Certificate90H8Core.padding408 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host408 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host408 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags408_2, Erdos23Certificate90H8Core.tagOK408_2, Erdos23Certificate90H8Core.tagLabel408_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host408 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags408_3, Erdos23Certificate90H8Core.tagOK408_3, Erdos23Certificate90H8Core.tagLabel408_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host408 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags408_4, Erdos23Certificate90H8Core.tagOK408_4, Erdos23Certificate90H8Core.tagLabel408_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host408 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags408_5, Erdos23Certificate90H8Core.tagOK408_5, Erdos23Certificate90H8Core.tagLabel408_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host408 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags408_6, Erdos23Certificate90H8Core.tagOK408_6, Erdos23Certificate90H8Core.tagLabel408_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host408 = -4825989888040597093171200000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host408 tags4 tags5).trans Erdos23Certificate90H8Core.number408_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host408 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host408 Erdos23Certificate90H8Core.tags408_5 Erdos23Certificate90H8Core.tagOK408_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host408 tags5).trans (hs.trans Erdos23Certificate90H8Core.number408_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host408 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host408 tags6).trans Erdos23Certificate90H8Core.number408_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host408 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host408 tags6).trans Erdos23Certificate90H8Core.number408_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host408 = 0 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host408 tags6).trans Erdos23Certificate90H8Core.number408_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host408 = -245036911425101300736000000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host408 tags6).trans Erdos23Certificate90H8Core.number408_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host408 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host408 tags6).trans Erdos23Certificate90H8Core.number408_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host408 = -10045316173868949933395433498074112000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host408 tags6).trans Erdos23Certificate90H8Core.number408_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host408 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host408 tags6).trans Erdos23Certificate90H8Core.number408_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host408 = -612624189874744650638967004647383040 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host408 Erdos23Certificate90H8Core.tags408_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host408 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number408_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host408 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host408 Erdos23Certificate90H8Core.tags408_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host408 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number408_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host408 = -448728960375539644910709020088729600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host408 Erdos23Certificate90H8Core.tags408_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host408 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number408_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host408 = 459759059582085486681866901422899200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host408 Erdos23Certificate90H8Core.tags408_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host408 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number408_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host408 = 620514340633663784218982916543283200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host408 Erdos23Certificate90H8Core.tags408_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host408 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number408_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host408 = 14842621121945822770632443937792000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host408 Erdos23Certificate90H8Core.tags408_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host408 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number408_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host408 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host408 Erdos23Certificate90H8Core.tags408_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host408 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number408_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host408 = 6752599597950450961598976151226695680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host408 Erdos23Certificate90H8Core.tags408_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host408 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number408_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host408 = -31480118382701885916529507234406400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host408 Erdos23Certificate90H8Core.tags408_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host408 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number408_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host408 = 171405390454829627041360579446374400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host408 Erdos23Certificate90H8Core.tags408_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host408 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number408_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host408 = 11525230172620165253405699447193600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host408 Erdos23Certificate90H8Core.tags408_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host408 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number408_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host408 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host408 = -3434495259150893263151415982782297600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost408
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host408 = -11613025261202931924355030320802690560 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host408).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked409 : score (matrix 8 0xccce5b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host409 = matrix 8 0xccce5b3 :=
    Erdos23Certificate90H8.padded_eq 0xccce5b3 Erdos23Certificate90H8Core.padding409 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host409 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host409 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags409_2, Erdos23Certificate90H8Core.tagOK409_2, Erdos23Certificate90H8Core.tagLabel409_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host409 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags409_3, Erdos23Certificate90H8Core.tagOK409_3, Erdos23Certificate90H8Core.tagLabel409_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host409 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags409_4, Erdos23Certificate90H8Core.tagOK409_4, Erdos23Certificate90H8Core.tagLabel409_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host409 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags409_5, Erdos23Certificate90H8Core.tagOK409_5, Erdos23Certificate90H8Core.tagLabel409_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host409 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags409_6, Erdos23Certificate90H8Core.tagOK409_6, Erdos23Certificate90H8Core.tagLabel409_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host409 = -5557200477137657258803200000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host409 tags4 tags5).trans Erdos23Certificate90H8Core.number409_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host409 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host409 Erdos23Certificate90H8Core.tags409_5 Erdos23Certificate90H8Core.tagOK409_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host409 tags5).trans (hs.trans Erdos23Certificate90H8Core.number409_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host409 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host409 tags6).trans Erdos23Certificate90H8Core.number409_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host409 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host409 tags6).trans Erdos23Certificate90H8Core.number409_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host409 = 0 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host409 tags6).trans Erdos23Certificate90H8Core.number409_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host409 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host409 tags6).trans Erdos23Certificate90H8Core.number409_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host409 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host409 tags6).trans Erdos23Certificate90H8Core.number409_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host409 = -163370875809803026945634578427904000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host409 tags6).trans Erdos23Certificate90H8Core.number409_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host409 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host409 tags6).trans Erdos23Certificate90H8Core.number409_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host409 = 8307084347541182152206057115978629120 := by
    exact (blockEq9 Erdos23Certificate90H8Core.host409 symm tags4).trans Erdos23Certificate90H8Core.number409_Grams0
  have bb10 : block10 Erdos23Certificate90H8Core.host409 = 0 := by
    exact (blockEq10 Erdos23Certificate90H8Core.host409 symm tags4).trans Erdos23Certificate90H8Core.number409_Grams1
  have bb11 : block11 Erdos23Certificate90H8Core.host409 = -800778106608199426393417285632000000 := by
    exact (blockEq11 Erdos23Certificate90H8Core.host409 symm tags2).trans Erdos23Certificate90H8Core.number409_Grams2
  have bb12 : block12 Erdos23Certificate90H8Core.host409 = 0 := by
    exact (blockEq12 Erdos23Certificate90H8Core.host409 symm tags4).trans Erdos23Certificate90H8Core.number409_Grams3
  have bb13 : block13 Erdos23Certificate90H8Core.host409 = 5958716414580226340658186776425267200 := by
    exact (blockEq13 Erdos23Certificate90H8Core.host409 symm tags4).trans Erdos23Certificate90H8Core.number409_Grams4
  have bb14 : block14 Erdos23Certificate90H8Core.host409 = 0 := by
    exact (blockEq14 Erdos23Certificate90H8Core.host409 symm tags3).trans Erdos23Certificate90H8Core.number409_Grams5
  have bb15 : block15 Erdos23Certificate90H8Core.host409 = 0 := by
    exact (blockEq15 Erdos23Certificate90H8Core.host409 symm tags4).trans Erdos23Certificate90H8Core.number409_Grams6
  have bb16 : block16 Erdos23Certificate90H8Core.host409 = 0 := by
    exact (blockEq16 Erdos23Certificate90H8Core.host409 symm tags4).trans Erdos23Certificate90H8Core.number409_Grams7
  have bb17 : block17 Erdos23Certificate90H8Core.host409 = 172283065800035093181021912750489600 := by
    exact (blockEq17 Erdos23Certificate90H8Core.host409 symm tags4).trans Erdos23Certificate90H8Core.number409_Grams8
  have bb18 : block18 Erdos23Certificate90H8Core.host409 = -192331486686369976636286030561280000 := by
    exact (blockEq18 Erdos23Certificate90H8Core.host409 symm tags3).trans Erdos23Certificate90H8Core.number409_Grams9
  have bb19 : block19 Erdos23Certificate90H8Core.host409 = 0 := by
    exact (blockEq19 Erdos23Certificate90H8Core.host409 symm tags3).trans Erdos23Certificate90H8Core.number409_Grams10
  have bb20 : block20 Erdos23Certificate90H8Core.host409 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host409 = 5360160555039997409218945754779238400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost409
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host409 = -150122941497273812612203270184163655680 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host409).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
