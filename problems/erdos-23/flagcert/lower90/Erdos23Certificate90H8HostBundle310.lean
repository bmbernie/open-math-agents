import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreQuad54Proof
import Erdos23Certificate90H8CoreQuad53Proof
import Erdos23Certificate90H8CoreBoost51Proof
import Erdos23Certificate90H8CoreHalf50Proof
import Erdos23Certificate90H8CoreBoost49Proof
import Erdos23Certificate90H8CoreQuad48Proof
import Erdos23Certificate90H8CoreBoost47Proof
import Erdos23Certificate90H8CoreHalf46Proof
import Erdos23Certificate90H8CoreQuad44Proof
import Erdos23Certificate90H8CoreBoost41Proof
import Erdos23Certificate90H8CoreBoost38Proof
import Erdos23Certificate90H8CoreHost310Pairs
import Erdos23Certificate90H8CoreHost310Grams
import Erdos23Certificate90H8WideWindow300
import Erdos23Certificate90H8CoreHost311Pairs
import Erdos23Certificate90H8CoreHost311Grams
import Erdos23Certificate90H8CoreHost312Pairs
import Erdos23Certificate90H8CoreHost312Grams
import Erdos23Certificate90H8CoreHost313Pairs
import Erdos23Certificate90H8CoreHost313Grams
import Erdos23Certificate90H8CoreHost314Pairs
import Erdos23Certificate90H8CoreHost314Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked310 : score (matrix 8 0x20405b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host310 = matrix 8 0x20405b3 :=
    Erdos23Certificate90H8.padded_eq 0x20405b3 Erdos23Certificate90H8Core.padding310 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host310 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host310 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags310_2, Erdos23Certificate90H8Core.tagOK310_2, Erdos23Certificate90H8Core.tagLabel310_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host310 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags310_3, Erdos23Certificate90H8Core.tagOK310_3, Erdos23Certificate90H8Core.tagLabel310_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host310 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags310_4, Erdos23Certificate90H8Core.tagOK310_4, Erdos23Certificate90H8Core.tagLabel310_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host310 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags310_5, Erdos23Certificate90H8Core.tagOK310_5, Erdos23Certificate90H8Core.tagLabel310_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host310 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags310_6, Erdos23Certificate90H8Core.tagOK310_6, Erdos23Certificate90H8Core.tagLabel310_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host310 = -711589813226758216396800000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host310 tags4 tags5).trans Erdos23Certificate90H8Core.number310_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host310 = 38849311466302740480000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host310 Erdos23Certificate90H8Core.tags310_5 Erdos23Certificate90H8Core.tagOK310_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host310 tags5).trans (hs.trans Erdos23Certificate90H8Core.number310_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host310 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host310 tags6).trans Erdos23Certificate90H8Core.number310_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host310 = 424974052193235910041600000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host310 tags6).trans Erdos23Certificate90H8Core.number310_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host310 = -1606550120553274392545280000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host310 tags6).trans Erdos23Certificate90H8Core.number310_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host310 = 160048914354009107062806241741824000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host310 tags6).trans Erdos23Certificate90H8Core.number310_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host310 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host310 tags6).trans Erdos23Certificate90H8Core.number310_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host310 = 303475590238663975587840000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host310 tags6).trans Erdos23Certificate90H8Core.number310_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host310 = -1165462439509511700480000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host310 tags6).trans Erdos23Certificate90H8Core.number310_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host310 = 1627613408197854199583626244759285760 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host310 Erdos23Certificate90H8Core.tags310_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host310 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number310_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host310 = -195433029716525565648708387132887040 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host310 Erdos23Certificate90H8Core.tags310_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host310 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number310_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host310 = 151254494489420478271404808165785600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host310 symm Erdos23Certificate90H8Core.tags310_2 Erdos23Certificate90H8Core.tagOK310_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host310 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number310_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host310 = 330538815560854293104010878540881920 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host310 Erdos23Certificate90H8Core.tags310_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host310 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number310_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host310 = 275241246730351496167735123755171840 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host310 Erdos23Certificate90H8Core.tags310_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host310 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number310_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host310 = 401594936369760377655885969849446400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host310 symm Erdos23Certificate90H8Core.tags310_3 Erdos23Certificate90H8Core.tagOK310_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host310 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number310_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host310 = 126073709495567142760815852667576320 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host310 Erdos23Certificate90H8Core.tags310_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host310 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number310_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host310 = -118649532776721562939858979311042560 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host310 Erdos23Certificate90H8Core.tags310_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host310 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number310_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host310 = -252285000133963160204882853331322880 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host310 Erdos23Certificate90H8Core.tags310_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host310 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number310_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host310 = 138121018438590337936936081794508800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host310 symm Erdos23Certificate90H8Core.tags310_3 Erdos23Certificate90H8Core.tagOK310_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host310 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number310_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host310 = -125927421058643844197050954894540800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host310 symm Erdos23Certificate90H8Core.tags310_3 Erdos23Certificate90H8Core.tagOK310_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host310 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number310_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host310 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host310 = -966447314110982857311823973336582400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost310
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host310 = -262196481769052292223946731895040 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host310).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked311 : score (matrix 8 0x40405b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host311 = matrix 8 0x40405b3 :=
    Erdos23Certificate90H8.padded_eq 0x40405b3 Erdos23Certificate90H8Core.padding311 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host311 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host311 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags311_2, Erdos23Certificate90H8Core.tagOK311_2, Erdos23Certificate90H8Core.tagLabel311_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host311 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags311_3, Erdos23Certificate90H8Core.tagOK311_3, Erdos23Certificate90H8Core.tagLabel311_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host311 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags311_4, Erdos23Certificate90H8Core.tagOK311_4, Erdos23Certificate90H8Core.tagLabel311_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host311 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags311_5, Erdos23Certificate90H8Core.tagOK311_5, Erdos23Certificate90H8Core.tagLabel311_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host311 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags311_6, Erdos23Certificate90H8Core.tagOK311_6, Erdos23Certificate90H8Core.tagLabel311_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host311 = 15215981357353435997184000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host311 tags4 tags5).trans Erdos23Certificate90H8Core.number311_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host311 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host311 Erdos23Certificate90H8Core.tags311_5 Erdos23Certificate90H8Core.tagOK311_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host311 tags5).trans (hs.trans Erdos23Certificate90H8Core.number311_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host311 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host311 tags6).trans Erdos23Certificate90H8Core.number311_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host311 = -215297366746430282441194602146304000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host311 tags6).trans Erdos23Certificate90H8Core.number311_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host311 = -899690684129334595250183418527232000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host311 tags6).trans Erdos23Certificate90H8Core.number311_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host311 = -281689220694749000074743744391680000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host311 tags6).trans Erdos23Certificate90H8Core.number311_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host311 = -232421462651504009085439107644928000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host311 tags6).trans Erdos23Certificate90H8Core.number311_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host311 = 2887176452875218165150720000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host311 tags6).trans Erdos23Certificate90H8Core.number311_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host311 = -62926372861947812099017725714432000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host311 tags6).trans Erdos23Certificate90H8Core.number311_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host311 = -248862191022870482027538885752709120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host311 Erdos23Certificate90H8Core.tags311_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host311 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number311_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host311 = 702851308044910472098995658493921280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host311 Erdos23Certificate90H8Core.tags311_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host311 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number311_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host311 = 67838902340152338414979659502387200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host311 Erdos23Certificate90H8Core.tags311_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host311 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number311_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host311 = 199106112924023638681956311507865600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host311 Erdos23Certificate90H8Core.tags311_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host311 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number311_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host311 = 174749806424339451136827947605463040 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host311 Erdos23Certificate90H8Core.tags311_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host311 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number311_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host311 = 86064647570146388632498666981632000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host311 Erdos23Certificate90H8Core.tags311_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host311 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number311_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host311 = 340369452150165505163231242524426240 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host311 Erdos23Certificate90H8Core.tags311_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host311 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number311_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host311 = -1371419345751647157144058952880783360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host311 Erdos23Certificate90H8Core.tags311_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host311 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number311_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host311 = 32343177231398248250752480980142080 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host311 Erdos23Certificate90H8Core.tags311_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host311 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number311_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host311 = -8180904833445658434507759175372800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host311 Erdos23Certificate90H8Core.tags311_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host311 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number311_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host311 = -98348864704994048854760521924608000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host311 Erdos23Certificate90H8Core.tags311_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host311 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number311_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host311 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host311 = -1087142454157611847883794405897305600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost311
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host311 = -263026636827249768093156459517440 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host311).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked312 : score (matrix 8 0x1005b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host312 = matrix 8 0x1005b3 :=
    Erdos23Certificate90H8.padded_eq 0x1005b3 Erdos23Certificate90H8Core.padding312 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host312 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host312 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags312_2, Erdos23Certificate90H8Core.tagOK312_2, Erdos23Certificate90H8Core.tagLabel312_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host312 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags312_3, Erdos23Certificate90H8Core.tagOK312_3, Erdos23Certificate90H8Core.tagLabel312_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host312 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags312_4, Erdos23Certificate90H8Core.tagOK312_4, Erdos23Certificate90H8Core.tagLabel312_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host312 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags312_5, Erdos23Certificate90H8Core.tagOK312_5, Erdos23Certificate90H8Core.tagLabel312_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host312 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags312_6, Erdos23Certificate90H8Core.tagOK312_6, Erdos23Certificate90H8Core.tagLabel312_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host312 = 1270473260533490355471360000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host312 tags4 tags5).trans Erdos23Certificate90H8Core.number312_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host312 = 47482491792147793920000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host312 Erdos23Certificate90H8Core.tags312_5 Erdos23Certificate90H8Core.tagOK312_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host312 tags5).trans (hs.trans Erdos23Certificate90H8Core.number312_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host312 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host312 tags6).trans Erdos23Certificate90H8Core.number312_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host312 = 2451378780311111893186560000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host312 tags6).trans Erdos23Certificate90H8Core.number312_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host312 = -1254262415194283004325099080276480000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host312 tags6).trans Erdos23Certificate90H8Core.number312_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host312 = 455663654200023195387448895491584000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host312 tags6).trans Erdos23Certificate90H8Core.number312_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host312 = -603290352570874223872383112034304000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host312 tags6).trans Erdos23Certificate90H8Core.number312_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host312 = 104869797281437150448640000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host312 tags6).trans Erdos23Certificate90H8Core.number312_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host312 = -381585895475352213381120000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host312 tags6).trans Erdos23Certificate90H8Core.number312_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host312 = -611852176693989908645464788086108160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host312 Erdos23Certificate90H8Core.tags312_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host312 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number312_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host312 = -177692606126371261042744431378309120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host312 Erdos23Certificate90H8Core.tags312_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host312 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number312_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host312 = 12913446237886992566545965903052800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host312 Erdos23Certificate90H8Core.tags312_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host312 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number312_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host312 = 111849708796741888645642300739358720 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host312 Erdos23Certificate90H8Core.tags312_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host312 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number312_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host312 = -207456146747443866522868425760296960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host312 Erdos23Certificate90H8Core.tags312_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host312 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number312_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host312 = -17158145401314361003411494116812800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host312 Erdos23Certificate90H8Core.tags312_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host312 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number312_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host312 = 1113059646870301978412847416812339200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host312 Erdos23Certificate90H8Core.tags312_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host312 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number312_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host312 = -1444554538800678321997983225224601600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host312 Erdos23Certificate90H8Core.tags312_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host312 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number312_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host312 = 22373212257774780402283937931002880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host312 Erdos23Certificate90H8Core.tags312_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host312 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number312_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host312 = -48649378630761181766465933677516800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host312 Erdos23Certificate90H8Core.tags312_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host312 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number312_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host312 = 70529711879432092831176316826419200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host312 Erdos23Certificate90H8Core.tags312_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host312 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number312_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host312 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host312 = -914354629168355594793950231844172800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost312
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host312 = -262574649075816078985888694845440 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host312).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked313 : score (matrix 8 0x41005b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host313 = matrix 8 0x41005b3 :=
    Erdos23Certificate90H8.padded_eq 0x41005b3 Erdos23Certificate90H8Core.padding313 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host313 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host313 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags313_2, Erdos23Certificate90H8Core.tagOK313_2, Erdos23Certificate90H8Core.tagLabel313_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host313 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags313_3, Erdos23Certificate90H8Core.tagOK313_3, Erdos23Certificate90H8Core.tagLabel313_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host313 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags313_4, Erdos23Certificate90H8Core.tagOK313_4, Erdos23Certificate90H8Core.tagLabel313_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host313 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags313_5, Erdos23Certificate90H8Core.tagOK313_5, Erdos23Certificate90H8Core.tagLabel313_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host313 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags313_6, Erdos23Certificate90H8Core.tagOK313_6, Erdos23Certificate90H8Core.tagLabel313_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host313 = -425100596998588535033856000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host313 tags4 tags5).trans Erdos23Certificate90H8Core.number313_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host313 = 38849311466302740480000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host313 Erdos23Certificate90H8Core.tags313_5 Erdos23Certificate90H8Core.tagOK313_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host313 tags5).trans (hs.trans Erdos23Certificate90H8Core.number313_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host313 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host313 tags6).trans Erdos23Certificate90H8Core.number313_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host313 = 424974052193235910041600000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host313 tags6).trans Erdos23Certificate90H8Core.number313_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host313 = 1573199111225480397745620658037760000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host313 tags6).trans Erdos23Certificate90H8Core.number313_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host313 = 224977223907339201662461235905536000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host313 tags6).trans Erdos23Certificate90H8Core.number313_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host313 = 148560847719096555740589043415040000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host313 tags6).trans Erdos23Certificate90H8Core.number313_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host313 = -54641194539750669312000000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host313 tags6).trans Erdos23Certificate90H8Core.number313_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host313 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host313 tags6).trans Erdos23Certificate90H8Core.number313_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host313 = -492502951462870102851004156252139520 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host313 Erdos23Certificate90H8Core.tags313_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host313 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number313_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host313 = 19626009319222898313340281932881920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host313 Erdos23Certificate90H8Core.tags313_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host313 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number313_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host313 = 76416695603774634169565096450457600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host313 Erdos23Certificate90H8Core.tags313_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host313 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number313_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host313 = -785599112802605236405580182998343680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host313 Erdos23Certificate90H8Core.tags313_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host313 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number313_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host313 = 457064111117370015972852763008000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host313 Erdos23Certificate90H8Core.tags313_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host313 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number313_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host313 = -3121548730337421596193059125555200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host313 Erdos23Certificate90H8Core.tags313_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host313 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number313_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host313 = 977151141190965863578805188526776320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host313 Erdos23Certificate90H8Core.tags313_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host313 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number313_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host313 = -481368584999740337819986510848983040 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host313 Erdos23Certificate90H8Core.tags313_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host313 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number313_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host313 = 21247305559004217945756297683957760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host313 Erdos23Certificate90H8Core.tags313_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host313 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number313_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host313 = -370872275469492545770939023475353600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host313 Erdos23Certificate90H8Core.tags313_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host313 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number313_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host313 = -342889560319478733476099714757427200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host313 Erdos23Certificate90H8Core.tags313_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host313 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number313_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host313 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host313 = -1006232912340641567905586969480544000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost313
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host313 = -262928361712714520655051977936640 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host313).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked314 : score (matrix 8 0x81005b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host314 = matrix 8 0x81005b3 :=
    Erdos23Certificate90H8.padded_eq 0x81005b3 Erdos23Certificate90H8Core.padding314 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host314 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host314 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags314_2, Erdos23Certificate90H8Core.tagOK314_2, Erdos23Certificate90H8Core.tagLabel314_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host314 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags314_3, Erdos23Certificate90H8Core.tagOK314_3, Erdos23Certificate90H8Core.tagLabel314_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host314 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags314_4, Erdos23Certificate90H8Core.tagOK314_4, Erdos23Certificate90H8Core.tagLabel314_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host314 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags314_5, Erdos23Certificate90H8Core.tagOK314_5, Erdos23Certificate90H8Core.tagLabel314_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host314 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags314_6, Erdos23Certificate90H8Core.tagOK314_6, Erdos23Certificate90H8Core.tagLabel314_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host314 = -807525419878176937749504000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host314 tags4 tags5).trans Erdos23Certificate90H8Core.number314_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host314 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host314 Erdos23Certificate90H8Core.tags314_5 Erdos23Certificate90H8Core.tagOK314_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host314 tags5).trans (hs.trans Erdos23Certificate90H8Core.number314_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host314 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host314 tags6).trans Erdos23Certificate90H8Core.number314_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host314 = 154905207409611849485595609695232000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host314 tags6).trans Erdos23Certificate90H8Core.number314_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host314 = 1613110362719254310409420580213248000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host314 tags6).trans Erdos23Certificate90H8Core.number314_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host314 = -849636705410239105711952022044160000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host314 tags6).trans Erdos23Certificate90H8Core.number314_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host314 = -2140130546409039518449345638481920000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host314 tags6).trans Erdos23Certificate90H8Core.number314_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host314 = 331653465789705413544960000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host314 tags6).trans Erdos23Certificate90H8Core.number314_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host314 = -52777652224999246110720000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host314 tags6).trans Erdos23Certificate90H8Core.number314_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host314 = -171340640861495962697979679757905920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host314 Erdos23Certificate90H8Core.tags314_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host314 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number314_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host314 = 342188867023056241247721246293237760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host314 Erdos23Certificate90H8Core.tags314_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host314 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number314_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host314 = -11192741246537629669123463739801600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host314 Erdos23Certificate90H8Core.tags314_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host314 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number314_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host314 = 991004665920107334969032937177292800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host314 Erdos23Certificate90H8Core.tags314_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host314 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number314_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host314 = 213613785721099389181189941661347840 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host314 Erdos23Certificate90H8Core.tags314_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host314 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number314_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host314 = 33994871329604291377172185687603200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host314 Erdos23Certificate90H8Core.tags314_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host314 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number314_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host314 = 352931863161480030384697791867801600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host314 Erdos23Certificate90H8Core.tags314_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host314 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number314_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host314 = 365976131470317287149017642553036800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host314 Erdos23Certificate90H8Core.tags314_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host314 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number314_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host314 = 80916317467878217263252347060966400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host314 Erdos23Certificate90H8Core.tags314_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host314 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number314_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host314 = 17049687449411558300191502397235200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host314 Erdos23Certificate90H8Core.tags314_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host314 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number314_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host314 = -26259029234479976421843830321971200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host314 Erdos23Certificate90H8Core.tags314_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host314 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number314_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host314 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host314 = -438745309524111085810789186576972800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost314
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host314 = -262819327553539309006036315729920 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host314).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
