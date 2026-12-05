import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreHost340Pairs
import Erdos23Certificate90H8CoreHost340Grams
import Erdos23Certificate90H8WideWindow330
import Erdos23Certificate90H8CoreHost341Pairs
import Erdos23Certificate90H8CoreHost341Grams
import Erdos23Certificate90H8CoreHost342Pairs
import Erdos23Certificate90H8CoreHost342Grams
import Erdos23Certificate90H8CoreHost343Pairs
import Erdos23Certificate90H8CoreHost343Grams
import Erdos23Certificate90H8CoreHost344Pairs
import Erdos23Certificate90H8CoreHost344Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked340 : score (matrix 8 0x12319b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host340 = matrix 8 0x12319b3 :=
    Erdos23Certificate90H8.padded_eq 0x12319b3 Erdos23Certificate90H8Core.padding340 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host340 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host340 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags340_2, Erdos23Certificate90H8Core.tagOK340_2, Erdos23Certificate90H8Core.tagLabel340_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host340 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags340_3, Erdos23Certificate90H8Core.tagOK340_3, Erdos23Certificate90H8Core.tagLabel340_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host340 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags340_4, Erdos23Certificate90H8Core.tagOK340_4, Erdos23Certificate90H8Core.tagLabel340_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host340 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags340_5, Erdos23Certificate90H8Core.tagOK340_5, Erdos23Certificate90H8Core.tagLabel340_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host340 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags340_6, Erdos23Certificate90H8Core.tagOK340_6, Erdos23Certificate90H8Core.tagLabel340_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host340 = -189765615745115830683648000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host340 tags4 tags5).trans Erdos23Certificate90H8Core.number340_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host340 = 12949770488767580160000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host340 Erdos23Certificate90H8Core.tags340_5 Erdos23Certificate90H8Core.tagOK340_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host340 tags5).trans (hs.trans Erdos23Certificate90H8Core.number340_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host340 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host340 tags6).trans Erdos23Certificate90H8Core.number340_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host340 = 148535882895784051261440000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host340 tags6).trans Erdos23Certificate90H8Core.number340_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host340 = 945082935416206228561920000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host340 tags6).trans Erdos23Certificate90H8Core.number340_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host340 = 522180931711778214747521809775616000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host340 tags6).trans Erdos23Certificate90H8Core.number340_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host340 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host340 tags6).trans Erdos23Certificate90H8Core.number340_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host340 = -1944641710764739805311939225038336000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host340 tags6).trans Erdos23Certificate90H8Core.number340_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host340 = -265294772051803731578880000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host340 tags6).trans Erdos23Certificate90H8Core.number340_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host340 = -3861954890056141453959006203627397120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host340 Erdos23Certificate90H8Core.tags340_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host340 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number340_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host340 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host340 Erdos23Certificate90H8Core.tags340_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host340 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number340_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host340 = -31919948965948281591615327004262400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host340 Erdos23Certificate90H8Core.tags340_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host340 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number340_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host340 = 1343782717840574047736307764570050560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host340 Erdos23Certificate90H8Core.tags340_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host340 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number340_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host340 = 1644407960579336338153436983887175680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host340 Erdos23Certificate90H8Core.tags340_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host340 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number340_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host340 = -299649619650680843735319902626406400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host340 Erdos23Certificate90H8Core.tags340_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host340 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number340_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host340 = 1902524316137395016274109360918609920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host340 Erdos23Certificate90H8Core.tags340_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host340 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number340_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host340 = 892141314300338864538951639985766400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host340 Erdos23Certificate90H8Core.tags340_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host340 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number340_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host340 = -511044393662294167142446750780584960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host340 Erdos23Certificate90H8Core.tags340_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host340 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number340_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host340 = 462319099627897624842389072535091200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host340 Erdos23Certificate90H8Core.tags340_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host340 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number340_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host340 = -267651964439061258099010178108620800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host340 Erdos23Certificate90H8Core.tags340_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host340 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number340_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host340 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host340 = -502264864153019197551458608036473600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost340
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host340 = -262850490726603377247563549771520 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host340).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked341 : score (matrix 8 0x499b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host341 = matrix 8 0x499b3 :=
    Erdos23Certificate90H8.padded_eq 0x499b3 Erdos23Certificate90H8Core.padding341 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host341 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host341 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags341_2, Erdos23Certificate90H8Core.tagOK341_2, Erdos23Certificate90H8Core.tagLabel341_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host341 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags341_3, Erdos23Certificate90H8Core.tagOK341_3, Erdos23Certificate90H8Core.tagLabel341_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host341 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags341_4, Erdos23Certificate90H8Core.tagOK341_4, Erdos23Certificate90H8Core.tagLabel341_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host341 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags341_5, Erdos23Certificate90H8Core.tagOK341_5, Erdos23Certificate90H8Core.tagLabel341_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host341 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags341_6, Erdos23Certificate90H8Core.tagOK341_6, Erdos23Certificate90H8Core.tagLabel341_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host341 = 569502638112214444087296000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host341 tags4 tags5).trans Erdos23Certificate90H8Core.number341_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host341 = 30216131140457687040000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host341 Erdos23Certificate90H8Core.tags341_5 Erdos23Certificate90H8Core.tagOK341_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host341 tags5).trans (hs.trans Erdos23Certificate90H8Core.number341_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host341 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host341 tags6).trans Erdos23Certificate90H8Core.number341_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host341 = -392102669959178499256320000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host341 tags6).trans Erdos23Certificate90H8Core.number341_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host341 = 125818605547597118940452923161600000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host341 tags6).trans Erdos23Certificate90H8Core.number341_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host341 = -440094666398778800736333777340416000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host341 tags6).trans Erdos23Certificate90H8Core.number341_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host341 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host341 tags6).trans Erdos23Certificate90H8Core.number341_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host341 = -1576268674694092886733283457917440000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host341 tags6).trans Erdos23Certificate90H8Core.number341_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host341 = -269279781474042463703040000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host341 tags6).trans Erdos23Certificate90H8Core.number341_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host341 = 1693511815196689695425193596439920640 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host341 Erdos23Certificate90H8Core.tags341_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host341 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number341_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host341 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host341 Erdos23Certificate90H8Core.tags341_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host341 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number341_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host341 = -11004663060632173176737254637568000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host341 Erdos23Certificate90H8Core.tags341_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host341 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number341_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host341 = 128129357490957818650602914777395200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host341 Erdos23Certificate90H8Core.tags341_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host341 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number341_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host341 = -3335893772169399564764028719063040 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host341 Erdos23Certificate90H8Core.tags341_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host341 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number341_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host341 = -241291251983144205878156543742566400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host341 Erdos23Certificate90H8Core.tags341_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host341 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number341_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host341 = 935292807335323846217997952187719680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host341 Erdos23Certificate90H8Core.tags341_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host341 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number341_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host341 = 277721758397361101654429605384519680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host341 Erdos23Certificate90H8Core.tags341_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host341 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number341_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host341 = 86897254827663916576238769389614080 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host341 Erdos23Certificate90H8Core.tags341_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host341 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number341_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host341 = 40258213514541572642217910474905600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host341 Erdos23Certificate90H8Core.tags341_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host341 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number341_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host341 = -149656354048637215350857743564800000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host341 Erdos23Certificate90H8Core.tags341_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host341 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number341_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host341 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host341 = -804577601186670703991615031628166400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost341
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host341 = -262975014539147156678165734344960 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host341).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked342 : score (matrix 8 0x2499b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host342 = matrix 8 0x2499b3 :=
    Erdos23Certificate90H8.padded_eq 0x2499b3 Erdos23Certificate90H8Core.padding342 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host342 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host342 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags342_2, Erdos23Certificate90H8Core.tagOK342_2, Erdos23Certificate90H8Core.tagLabel342_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host342 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags342_3, Erdos23Certificate90H8Core.tagOK342_3, Erdos23Certificate90H8Core.tagLabel342_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host342 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags342_4, Erdos23Certificate90H8Core.tagOK342_4, Erdos23Certificate90H8Core.tagLabel342_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host342 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags342_5, Erdos23Certificate90H8Core.tagOK342_5, Erdos23Certificate90H8Core.tagLabel342_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host342 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags342_6, Erdos23Certificate90H8Core.tagOK342_6, Erdos23Certificate90H8Core.tagLabel342_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host342 = 403844738034023521449984000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host342 tags4 tags5).trans Erdos23Certificate90H8Core.number342_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host342 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host342 Erdos23Certificate90H8Core.tags342_5 Erdos23Certificate90H8Core.tagOK342_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host342 tags5).trans (hs.trans Erdos23Certificate90H8Core.number342_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host342 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host342 tags6).trans Erdos23Certificate90H8Core.number342_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host342 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host342 tags6).trans Erdos23Certificate90H8Core.number342_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host342 = -125566645740066520943419659916800000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host342 tags6).trans Erdos23Certificate90H8Core.number342_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host342 = 1404232020000588658830765082329600000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host342 tags6).trans Erdos23Certificate90H8Core.number342_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host342 = -34529567052710723051520000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host342 tags6).trans Erdos23Certificate90H8Core.number342_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host342 = -480856227506898334164346487284224000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host342 tags6).trans Erdos23Certificate90H8Core.number342_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host342 = -1992504711119366062080000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host342 tags6).trans Erdos23Certificate90H8Core.number342_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host342 = 1248161676783372937070729737478092800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host342 Erdos23Certificate90H8Core.tags342_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host342 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number342_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host342 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host342 Erdos23Certificate90H8Core.tags342_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host342 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number342_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host342 = -106703076246946916377067714823782400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host342 Erdos23Certificate90H8Core.tags342_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host342 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number342_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host342 = -683969003281264723659875029788057600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host342 Erdos23Certificate90H8Core.tags342_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host342 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number342_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host342 = 403968897849566806765237223564021760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host342 Erdos23Certificate90H8Core.tags342_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host342 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number342_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host342 = -297419940417499401391457618856960000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host342 Erdos23Certificate90H8Core.tags342_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host342 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number342_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host342 = 90029387898342581067064491318374400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host342 Erdos23Certificate90H8Core.tags342_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host342 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number342_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host342 = -503370089470202336243796018109132800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host342 Erdos23Certificate90H8Core.tags342_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host342 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number342_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host342 = 84464998832375045039843531357015040 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host342 Erdos23Certificate90H8Core.tags342_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host342 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number342_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host342 = 9786453121803274427982212466278400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host342 Erdos23Certificate90H8Core.tags342_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host342 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number342_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host342 = -626937510708409325791707886583808000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host342 Erdos23Certificate90H8Core.tags342_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host342 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number342_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host342 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host342 = -783406118281519240470398248797600000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost342
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host342 = -262510896564063504062385646982400 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host342).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked343 : score (matrix 8 0x4499b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host343 = matrix 8 0x4499b3 :=
    Erdos23Certificate90H8.padded_eq 0x4499b3 Erdos23Certificate90H8Core.padding343 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host343 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host343 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags343_2, Erdos23Certificate90H8Core.tagOK343_2, Erdos23Certificate90H8Core.tagLabel343_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host343 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags343_3, Erdos23Certificate90H8Core.tagOK343_3, Erdos23Certificate90H8Core.tagLabel343_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host343 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags343_4, Erdos23Certificate90H8Core.tagOK343_4, Erdos23Certificate90H8Core.tagLabel343_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host343 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags343_5, Erdos23Certificate90H8Core.tagOK343_5, Erdos23Certificate90H8Core.tagLabel343_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host343 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags343_6, Erdos23Certificate90H8Core.tagOK343_6, Erdos23Certificate90H8Core.tagLabel343_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host343 = 23942056149776723245056000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host343 tags4 tags5).trans Erdos23Certificate90H8Core.number343_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host343 = 21582950814612633600000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host343 Erdos23Certificate90H8Core.tags343_5 Erdos23Certificate90H8Core.tagOK343_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host343 tags5).trans (hs.trans Erdos23Certificate90H8Core.number343_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host343 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host343 tags6).trans Erdos23Certificate90H8Core.number343_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host343 = -14538025231988692008960000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host343 tags6).trans Erdos23Certificate90H8Core.number343_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host343 = 1111371832321612454799360000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host343 tags6).trans Erdos23Certificate90H8Core.number343_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host343 = 1443782661996413572162560000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host343 tags6).trans Erdos23Certificate90H8Core.number343_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host343 = -178830400734102047293440000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host343 tags6).trans Erdos23Certificate90H8Core.number343_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host343 = -1766722438728227193780802967424000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host343 tags6).trans Erdos23Certificate90H8Core.number343_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host343 = 524518727573535421224960000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host343 tags6).trans Erdos23Certificate90H8Core.number343_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host343 = -150478708882613738289830880461844480 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host343 Erdos23Certificate90H8Core.tags343_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host343 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number343_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host343 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host343 Erdos23Certificate90H8Core.tags343_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host343 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number343_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host343 = -59196494366899268517552621182976000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host343 Erdos23Certificate90H8Core.tags343_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host343 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number343_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host343 = 225362926269454238050744823133265920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host343 Erdos23Certificate90H8Core.tags343_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host343 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number343_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host343 = -126253700650956442149225368762880000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host343 Erdos23Certificate90H8Core.tags343_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host343 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number343_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host343 = -144796608318892570648556859612979200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host343 Erdos23Certificate90H8Core.tags343_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host343 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number343_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host343 = -1324198374029798461347473616870604800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host343 Erdos23Certificate90H8Core.tags343_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host343 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number343_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host343 = 62543543945142179525938536910970880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host343 Erdos23Certificate90H8Core.tags343_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host343 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number343_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host343 = -139223978494778166846624504317306880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host343 Erdos23Certificate90H8Core.tags343_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host343 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number343_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host343 = -54694064230716647600074655100518400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host343 Erdos23Certificate90H8Core.tags343_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host343 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number343_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host343 = 11731391045959465885888267105075200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host343 Erdos23Certificate90H8Core.tags343_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host343 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number343_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host343 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host343 = 533833913208870156072156356719929600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost343
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host343 = -262790343596383915877489863868160 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host343).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked344 : score (matrix 8 0x12499b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host344 = matrix 8 0x12499b3 :=
    Erdos23Certificate90H8.padded_eq 0x12499b3 Erdos23Certificate90H8Core.padding344 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host344 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host344 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags344_2, Erdos23Certificate90H8Core.tagOK344_2, Erdos23Certificate90H8Core.tagLabel344_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host344 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags344_3, Erdos23Certificate90H8Core.tagOK344_3, Erdos23Certificate90H8Core.tagLabel344_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host344 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags344_4, Erdos23Certificate90H8Core.tagOK344_4, Erdos23Certificate90H8Core.tagLabel344_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host344 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags344_5, Erdos23Certificate90H8Core.tagOK344_5, Erdos23Certificate90H8Core.tagLabel344_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host344 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags344_6, Erdos23Certificate90H8Core.tagOK344_6, Erdos23Certificate90H8Core.tagLabel344_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host344 = -135137783570373816680448000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host344 tags4 tags5).trans Erdos23Certificate90H8Core.number344_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host344 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host344 Erdos23Certificate90H8Core.tags344_5 Erdos23Certificate90H8Core.tagOK344_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host344 tags5).trans (hs.trans Erdos23Certificate90H8Core.number344_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host344 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host344 tags6).trans Erdos23Certificate90H8Core.number344_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host344 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host344 tags6).trans Erdos23Certificate90H8Core.number344_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host344 = -14490651367130080665600000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host344 tags6).trans Erdos23Certificate90H8Core.number344_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host344 = 7258055686428013692825600000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host344 tags6).trans Erdos23Certificate90H8Core.number344_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host344 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host344 tags6).trans Erdos23Certificate90H8Core.number344_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host344 = -1370024353677997535448531890386944000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host344 tags6).trans Erdos23Certificate90H8Core.number344_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host344 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host344 tags6).trans Erdos23Certificate90H8Core.number344_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host344 = 709807404332757348199911302102384640 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host344 Erdos23Certificate90H8Core.tags344_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host344 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number344_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host344 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host344 Erdos23Certificate90H8Core.tags344_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host344 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number344_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host344 = -224602551198596101292731820880691200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host344 Erdos23Certificate90H8Core.tags344_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host344 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number344_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host344 = -1346007706418087553435195275277926400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host344 Erdos23Certificate90H8Core.tags344_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host344 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number344_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host344 = 1603833380869520697772709023205621760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host344 Erdos23Certificate90H8Core.tags344_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host344 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number344_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host344 = -616392235191064370455919707243315200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host344 Erdos23Certificate90H8Core.tags344_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host344 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number344_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host344 = -1819798509358982989011262561121894400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host344 Erdos23Certificate90H8Core.tags344_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host344 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number344_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host344 = -3606635598083598398317055794947686400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host344 Erdos23Certificate90H8Core.tags344_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host344 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number344_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host344 = 65400788491183042874187390097121280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host344 Erdos23Certificate90H8Core.tags344_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host344 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number344_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host344 = 215381250821846435855751401814835200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host344 Erdos23Certificate90H8Core.tags344_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host344 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number344_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host344 = -890685909367332560472097616560128000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host344 Erdos23Certificate90H8Core.tags344_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host344 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number344_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host344 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host344 = 171034524094387025224325590108876800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost344
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host344 = -262263195455163026357959089745920 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host344).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
