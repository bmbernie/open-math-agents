import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreHost305Pairs
import Erdos23Certificate90H8CoreHost305Grams
import Erdos23Certificate90H8WideWindow300
import Erdos23Certificate90H8CoreHost306Pairs
import Erdos23Certificate90H8CoreHost306Grams
import Erdos23Certificate90H8CoreHost307Pairs
import Erdos23Certificate90H8CoreHost307Grams
import Erdos23Certificate90H8CoreHost308Pairs
import Erdos23Certificate90H8CoreHost308Grams
import Erdos23Certificate90H8CoreHost309Pairs
import Erdos23Certificate90H8CoreHost309Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked305 : score (matrix 8 0x8105b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host305 = matrix 8 0x8105b3 :=
    Erdos23Certificate90H8.padded_eq 0x8105b3 Erdos23Certificate90H8Core.padding305 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host305 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host305 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags305_2, Erdos23Certificate90H8Core.tagOK305_2, Erdos23Certificate90H8Core.tagLabel305_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host305 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags305_3, Erdos23Certificate90H8Core.tagOK305_3, Erdos23Certificate90H8Core.tagLabel305_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host305 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags305_4, Erdos23Certificate90H8Core.tagOK305_4, Erdos23Certificate90H8Core.tagLabel305_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host305 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags305_5, Erdos23Certificate90H8Core.tagOK305_5, Erdos23Certificate90H8Core.tagLabel305_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host305 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags305_6, Erdos23Certificate90H8Core.tagOK305_6, Erdos23Certificate90H8Core.tagLabel305_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host305 = 705076647287513528788992000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host305 tags4 tags5).trans Erdos23Certificate90H8Core.number305_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host305 = -69065442606760427520000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host305 Erdos23Certificate90H8Core.tags305_5 Erdos23Certificate90H8Core.tagOK305_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host305 tags5).trans (hs.trans Erdos23Certificate90H8Core.number305_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host305 = -1292768301123834881955840000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host305 tags6).trans Erdos23Certificate90H8Core.number305_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host305 = -1583336384890070823936000000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host305 tags6).trans Erdos23Certificate90H8Core.number305_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host305 = 577687064860715338045440000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host305 tags6).trans Erdos23Certificate90H8Core.number305_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host305 = -704922531526418129971200000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host305 tags6).trans Erdos23Certificate90H8Core.number305_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host305 = -273363101714636781281280000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host305 tags6).trans Erdos23Certificate90H8Core.number305_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host305 = -54641194539750669312000000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host305 tags6).trans Erdos23Certificate90H8Core.number305_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host305 = 967039651161133120327680000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host305 tags6).trans Erdos23Certificate90H8Core.number305_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host305 = -151271404816447635090801064283658240 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host305 Erdos23Certificate90H8Core.tags305_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host305 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number305_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host305 = 206617582479995046853005035219558400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host305 Erdos23Certificate90H8Core.tags305_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host305 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number305_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host305 = 43851614396173918145072329782067200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host305 Erdos23Certificate90H8Core.tags305_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host305 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number305_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host305 = 833766518157785441924447716295270400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host305 Erdos23Certificate90H8Core.tags305_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host305 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number305_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host305 = 455346952775465209785794402079129600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host305 Erdos23Certificate90H8Core.tags305_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host305 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number305_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host305 = -35027902437909514573518176349081600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host305 Erdos23Certificate90H8Core.tags305_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host305 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number305_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host305 = 661765115693104514006566359341445120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host305 Erdos23Certificate90H8Core.tags305_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host305 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number305_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host305 = -1021333065777275288289903714665226240 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host305 Erdos23Certificate90H8Core.tags305_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host305 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number305_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host305 = 90995024694975707564569424384409600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host305 Erdos23Certificate90H8Core.tags305_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host305 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number305_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host305 = 24851053376520465441481190445312000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host305 Erdos23Certificate90H8Core.tags305_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host305 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number305_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host305 = -119841635388023623071518202681753600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host305 Erdos23Certificate90H8Core.tags305_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host305 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number305_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host305 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host305 = 738310663569981977627387718186950400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost305
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host305 = -263076367763506491624982245576960 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host305).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked306 : score (matrix 8 0x10105b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host306 = matrix 8 0x10105b3 :=
    Erdos23Certificate90H8.padded_eq 0x10105b3 Erdos23Certificate90H8Core.padding306 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host306 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host306 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags306_2, Erdos23Certificate90H8Core.tagOK306_2, Erdos23Certificate90H8Core.tagLabel306_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host306 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags306_3, Erdos23Certificate90H8Core.tagOK306_3, Erdos23Certificate90H8Core.tagLabel306_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host306 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags306_4, Erdos23Certificate90H8Core.tagOK306_4, Erdos23Certificate90H8Core.tagLabel306_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host306 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags306_5, Erdos23Certificate90H8Core.tagOK306_5, Erdos23Certificate90H8Core.tagLabel306_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host306 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags306_6, Erdos23Certificate90H8Core.tagOK306_6, Erdos23Certificate90H8Core.tagLabel306_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host306 = 978478441289784157814784000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host306 tags4 tags5).trans Erdos23Certificate90H8Core.number306_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host306 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host306 Erdos23Certificate90H8Core.tags306_5 Erdos23Certificate90H8Core.tagOK306_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host306 tags5).trans (hs.trans Erdos23Certificate90H8Core.number306_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host306 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host306 tags6).trans Erdos23Certificate90H8Core.number306_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host306 = -647211330417208244244480000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host306 tags6).trans Erdos23Certificate90H8Core.number306_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host306 = -991991380978024536130560000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host306 tags6).trans Erdos23Certificate90H8Core.number306_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host306 = -357512927654885516236800000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host306 tags6).trans Erdos23Certificate90H8Core.number306_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host306 = 683133245260259639408640000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host306 tags6).trans Erdos23Certificate90H8Core.number306_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host306 = 46517335539803989217280000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host306 tags6).trans Erdos23Certificate90H8Core.number306_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host306 = 424153575433663692503040000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host306 tags6).trans Erdos23Certificate90H8Core.number306_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host306 = -178627338620862392675173027020318720 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host306 Erdos23Certificate90H8Core.tags306_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host306 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number306_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host306 = -69177380838971182603907263384688640 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host306 Erdos23Certificate90H8Core.tags306_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host306 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number306_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host306 = 85224378163866866735303380053196800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host306 Erdos23Certificate90H8Core.tags306_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host306 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number306_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host306 = -62534996204595323245561305667215360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host306 Erdos23Certificate90H8Core.tags306_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host306 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number306_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host306 = 43696766095382021622832190811217920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host306 Erdos23Certificate90H8Core.tags306_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host306 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number306_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host306 = 204632821482658572252175680183091200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host306 Erdos23Certificate90H8Core.tags306_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host306 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number306_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host306 = 156692077795675900317378463654625280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host306 Erdos23Certificate90H8Core.tags306_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host306 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number306_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host306 = 13380652975556400349088438048378880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host306 Erdos23Certificate90H8Core.tags306_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host306 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number306_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host306 = 186130380480439608868284351221068800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host306 Erdos23Certificate90H8Core.tags306_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host306 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number306_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host306 = 1669460649545257643798777494425600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host306 Erdos23Certificate90H8Core.tags306_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host306 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number306_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host306 = -114180640588091579991602828024217600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host306 Erdos23Certificate90H8Core.tags306_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host306 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number306_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host306 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host306 = -402736219169227574572755647804678400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost306
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host306 = -263079305230242968234790435114240 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host306).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked307 : score (matrix 8 0x40105b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host307 = matrix 8 0x40105b3 :=
    Erdos23Certificate90H8.padded_eq 0x40105b3 Erdos23Certificate90H8Core.padding307 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host307 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host307 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags307_2, Erdos23Certificate90H8Core.tagOK307_2, Erdos23Certificate90H8Core.tagLabel307_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host307 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags307_3, Erdos23Certificate90H8Core.tagOK307_3, Erdos23Certificate90H8Core.tagLabel307_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host307 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags307_4, Erdos23Certificate90H8Core.tagOK307_4, Erdos23Certificate90H8Core.tagLabel307_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host307 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags307_5, Erdos23Certificate90H8Core.tagOK307_5, Erdos23Certificate90H8Core.tagLabel307_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host307 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags307_6, Erdos23Certificate90H8Core.tagOK307_6, Erdos23Certificate90H8Core.tagLabel307_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host307 = -251340156973556694134784000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host307 tags4 tags5).trans Erdos23Certificate90H8Core.number307_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host307 = 38849311466302740480000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host307 Erdos23Certificate90H8Core.tags307_5 Erdos23Certificate90H8Core.tagOK307_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host307 tags5).trans (hs.trans Erdos23Certificate90H8Core.number307_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host307 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host307 tags6).trans Erdos23Certificate90H8Core.number307_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host307 = 431805217901759420955210605740032000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host307 tags6).trans Erdos23Certificate90H8Core.number307_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host307 = -995848000877925215032320000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host307 tags6).trans Erdos23Certificate90H8Core.number307_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host307 = 1550649553212884062254568897430016000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host307 tags6).trans Erdos23Certificate90H8Core.number307_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host307 = -503920453855514164512269404147200000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host307 tags6).trans Erdos23Certificate90H8Core.number307_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host307 = -54641194539750669312000000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host307 tags6).trans Erdos23Certificate90H8Core.number307_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host307 = -297970572396095375802514153555968000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host307 tags6).trans Erdos23Certificate90H8Core.number307_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host307 = 254228533902909084885043984662343680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host307 Erdos23Certificate90H8Core.tags307_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host307 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number307_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host307 = -254666079641929970165728969499627520 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host307 Erdos23Certificate90H8Core.tags307_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host307 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number307_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host307 = 10525618993365982469312692464844800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host307 Erdos23Certificate90H8Core.tags307_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host307 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number307_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host307 = 99935272230884776795162170437591040 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host307 Erdos23Certificate90H8Core.tags307_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host307 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number307_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host307 = -432268709432311448913515716772382720 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host307 Erdos23Certificate90H8Core.tags307_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host307 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number307_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host307 = 9257413640182066154020811320627200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host307 Erdos23Certificate90H8Core.tags307_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host307 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number307_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host307 = 429401804855786892703003949086740480 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host307 Erdos23Certificate90H8Core.tags307_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host307 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number307_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host307 = 25058172669704362255719797238804480 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host307 Erdos23Certificate90H8Core.tags307_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host307 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number307_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host307 = 111021580325593914193073889374791680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host307 Erdos23Certificate90H8Core.tags307_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host307 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number307_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host307 = -150027573107302931026331333368934400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host307 Erdos23Certificate90H8Core.tags307_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host307 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number307_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host307 = 67664835605097481145413183429017600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host307 Erdos23Certificate90H8Core.tags307_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host307 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number307_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host307 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host307 = -87977384960142672780113671788614400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost307
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host307 = -262810980058357389047267947918080 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host307).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked308 : score (matrix 8 0x80105b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host308 = matrix 8 0x80105b3 :=
    Erdos23Certificate90H8.padded_eq 0x80105b3 Erdos23Certificate90H8Core.padding308 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host308 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host308 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags308_2, Erdos23Certificate90H8Core.tagOK308_2, Erdos23Certificate90H8Core.tagLabel308_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host308 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags308_3, Erdos23Certificate90H8Core.tagOK308_3, Erdos23Certificate90H8Core.tagLabel308_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host308 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags308_4, Erdos23Certificate90H8Core.tagOK308_4, Erdos23Certificate90H8Core.tagLabel308_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host308 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags308_5, Erdos23Certificate90H8Core.tagOK308_5, Erdos23Certificate90H8Core.tagLabel308_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host308 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags308_6, Erdos23Certificate90H8Core.tagOK308_6, Erdos23Certificate90H8Core.tagLabel308_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host308 = 945459003049683908696064000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host308 tags4 tags5).trans Erdos23Certificate90H8Core.number308_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host308 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host308 Erdos23Certificate90H8Core.tags308_5 Erdos23Certificate90H8Core.tagOK308_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host308 tags5).trans (hs.trans Erdos23Certificate90H8Core.number308_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host308 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host308 tags6).trans Erdos23Certificate90H8Core.number308_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host308 = 536080354793760852555344630599680000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host308 tags6).trans Erdos23Certificate90H8Core.number308_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host308 = -370236396038519643252743418527232000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host308 tags6).trans Erdos23Certificate90H8Core.number308_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host308 = -568857974779950029371006949196288000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host308 tags6).trans Erdos23Certificate90H8Core.number308_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host308 = -143659998008801696378880000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host308 tags6).trans Erdos23Certificate90H8Core.number308_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host308 = -139402882344174048230400000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host308 tags6).trans Erdos23Certificate90H8Core.number308_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host308 = 264999044729960904842605846444032000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host308 tags6).trans Erdos23Certificate90H8Core.number308_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host308 = 2208557984181463156800059219773440 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host308 Erdos23Certificate90H8Core.tags308_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host308 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number308_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host308 = 363345718802902094294726035467386880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host308 Erdos23Certificate90H8Core.tags308_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host308 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number308_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host308 = 31103161126647507044621239630233600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host308 Erdos23Certificate90H8Core.tags308_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host308 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number308_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host308 = -259714075175099901132836495859118080 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host308 Erdos23Certificate90H8Core.tags308_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host308 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number308_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host308 = 130998716826283458345216338969364480 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host308 Erdos23Certificate90H8Core.tags308_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host308 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number308_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host308 = -1735247296507679071794410149785600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host308 Erdos23Certificate90H8Core.tags308_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host308 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number308_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host308 = 135643504878147016459750683193896960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host308 Erdos23Certificate90H8Core.tags308_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host308 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number308_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host308 = 135549862626644400422338684261908480 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host308 Erdos23Certificate90H8Core.tags308_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host308 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number308_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host308 = 43289902822918844124409352243896320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host308 Erdos23Certificate90H8Core.tags308_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host308 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number308_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host308 = 33469126457180783610478226082508800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host308 Erdos23Certificate90H8Core.tags308_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host308 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number308_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host308 = -477919833617292722001121909741977600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host308 Erdos23Certificate90H8Core.tags308_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host308 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number308_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host308 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host308 = -660883453136982427124024802289555200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost308
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host308 = -262906299016913010452889651275520 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host308).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked309 : score (matrix 8 0x405b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host309 = matrix 8 0x405b3 :=
    Erdos23Certificate90H8.padded_eq 0x405b3 Erdos23Certificate90H8Core.padding309 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host309 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host309 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags309_2, Erdos23Certificate90H8Core.tagOK309_2, Erdos23Certificate90H8Core.tagLabel309_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host309 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags309_3, Erdos23Certificate90H8Core.tagOK309_3, Erdos23Certificate90H8Core.tagLabel309_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host309 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags309_4, Erdos23Certificate90H8Core.tagOK309_4, Erdos23Certificate90H8Core.tagLabel309_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host309 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags309_5, Erdos23Certificate90H8Core.tagOK309_5, Erdos23Certificate90H8Core.tagLabel309_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host309 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags309_6, Erdos23Certificate90H8Core.tagOK309_6, Erdos23Certificate90H8Core.tagLabel309_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host309 = 1148901700823146848872448000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host309 tags4 tags5).trans Erdos23Certificate90H8Core.number309_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host309 = 47482491792147793920000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host309 Erdos23Certificate90H8Core.tags309_5 Erdos23Certificate90H8Core.tagOK309_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host309 tags5).trans (hs.trans Erdos23Certificate90H8Core.number309_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host309 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host309 tags6).trans Erdos23Certificate90H8Core.number309_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host309 = -304849838027073396879360000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host309 tags6).trans Erdos23Certificate90H8Core.number309_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host309 = -1020719192314614245516919319833600000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host309 tags6).trans Erdos23Certificate90H8Core.number309_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host309 = 519006981368922613259365460164608000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host309 tags6).trans Erdos23Certificate90H8Core.number309_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host309 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host309 tags6).trans Erdos23Certificate90H8Core.number309_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host309 = 365539319182179628738560000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host309 tags6).trans Erdos23Certificate90H8Core.number309_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host309 = -437498124686081269493760000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host309 tags6).trans Erdos23Certificate90H8Core.number309_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host309 = 274189538850192577158054912207175680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host309 Erdos23Certificate90H8Core.tags309_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host309 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number309_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host309 = -350266362012011715488382555507916800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host309 Erdos23Certificate90H8Core.tags309_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host309 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number309_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host309 = 95392984411691629789268886847488000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host309 Erdos23Certificate90H8Core.tags309_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host309 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number309_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host309 = 491693233808211079345710917239664640 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host309 Erdos23Certificate90H8Core.tags309_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host309 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number309_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host309 = 196151257897039336209306608542433280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host309 Erdos23Certificate90H8Core.tags309_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host309 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number309_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host309 = 202653436288897387318018832039116800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host309 Erdos23Certificate90H8Core.tags309_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host309 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number309_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host309 = -702544503093223370468839651220889600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host309 Erdos23Certificate90H8Core.tags309_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host309 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number309_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host309 = -376220637454534418170776982350643200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host309 Erdos23Certificate90H8Core.tags309_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host309 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number309_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host309 = 153491304388372317873152669941416960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host309 Erdos23Certificate90H8Core.tags309_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host309 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number309_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host309 = 133585551593526046487542366642329600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host309 Erdos23Certificate90H8Core.tags309_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host309 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number309_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host309 = 253460294854880390391738234175488000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host309 Erdos23Certificate90H8Core.tags309_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host309 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number309_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host309 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host309 = -689712331478669744043127987729209600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost309
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host309 = -262893807000510697999608842538240 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host309).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
