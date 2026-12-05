import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreHost110Pairs
import Erdos23Certificate90H8CoreHost110Grams
import Erdos23Certificate90H8WideWindow105
import Erdos23Certificate90H8CoreHost111Pairs
import Erdos23Certificate90H8CoreHost111Grams
import Erdos23Certificate90H8CoreHost112Pairs
import Erdos23Certificate90H8CoreHost112Grams
import Erdos23Certificate90H8CoreHost113Pairs
import Erdos23Certificate90H8CoreHost113Grams
import Erdos23Certificate90H8CoreHost114Pairs
import Erdos23Certificate90H8CoreHost114Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked110 : score (matrix 8 0x8266113) < 0 := by
  have padded : Erdos23Certificate90H8Core.host110 = matrix 8 0x8266113 :=
    Erdos23Certificate90H8.padded_eq 0x8266113 Erdos23Certificate90H8Core.padding110 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host110 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host110 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags110_2, Erdos23Certificate90H8Core.tagOK110_2, Erdos23Certificate90H8Core.tagLabel110_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host110 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags110_3, Erdos23Certificate90H8Core.tagOK110_3, Erdos23Certificate90H8Core.tagLabel110_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host110 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags110_4, Erdos23Certificate90H8Core.tagOK110_4, Erdos23Certificate90H8Core.tagLabel110_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host110 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags110_5, Erdos23Certificate90H8Core.tagOK110_5, Erdos23Certificate90H8Core.tagLabel110_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host110 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags110_6, Erdos23Certificate90H8Core.tagOK110_6, Erdos23Certificate90H8Core.tagLabel110_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host110 = -2016716866167191886415872000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host110 tags4 tags5).trans Erdos23Certificate90H8Core.number110_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host110 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host110 Erdos23Certificate90H8Core.tags110_5 Erdos23Certificate90H8Core.tagOK110_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host110 tags5).trans (hs.trans Erdos23Certificate90H8Core.number110_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host110 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host110 tags6).trans Erdos23Certificate90H8Core.number110_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host110 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host110 tags6).trans Erdos23Certificate90H8Core.number110_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host110 = 166066151978147649338880000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host110 tags6).trans Erdos23Certificate90H8Core.number110_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host110 = -231414867157862829450240000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host110 tags6).trans Erdos23Certificate90H8Core.number110_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host110 = 2038144839874865819919360000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host110 tags6).trans Erdos23Certificate90H8Core.number110_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host110 = -692248399377131949327360000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host110 tags6).trans Erdos23Certificate90H8Core.number110_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host110 = 407266272070834328982256816908288000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host110 tags6).trans Erdos23Certificate90H8Core.number110_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host110 = -181933490854831830188795302127293440 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host110 Erdos23Certificate90H8Core.tags110_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host110 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number110_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host110 = 203316221111070466527993953773977600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host110 Erdos23Certificate90H8Core.tags110_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host110 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number110_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host110 = -12382060354880594722984101121228800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host110 Erdos23Certificate90H8Core.tags110_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host110 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number110_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host110 = 39955304364867381254982768472965120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host110 Erdos23Certificate90H8Core.tags110_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host110 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number110_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host110 = 145759532633434763714270630380922880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host110 Erdos23Certificate90H8Core.tags110_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host110 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number110_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host110 = 19465122461661465023821033105920000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host110 Erdos23Certificate90H8Core.tags110_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host110 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number110_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host110 = 135288487731869516747300436377763840 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host110 Erdos23Certificate90H8Core.tags110_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host110 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number110_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host110 = -276284271611384957850596145691914240 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host110 Erdos23Certificate90H8Core.tags110_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host110 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number110_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host110 = -30852615515543871795492556946357760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host110 Erdos23Certificate90H8Core.tags110_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host110 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number110_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host110 = -17669422308376914480825868688486400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host110 Erdos23Certificate90H8Core.tags110_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host110 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number110_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host110 = 256685395663156076404808619162009600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host110 Erdos23Certificate90H8Core.tags110_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host110 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number110_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host110 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host110 = 47291985650496398597611029162604800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost110
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host110 = -262679806800967720880687230828800 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host110).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked111 : score (matrix 8 0x313) < 0 := by
  have padded : Erdos23Certificate90H8Core.host111 = matrix 8 0x313 :=
    Erdos23Certificate90H8.padded_eq 0x313 Erdos23Certificate90H8Core.padding111 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host111 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host111 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags111_2, Erdos23Certificate90H8Core.tagOK111_2, Erdos23Certificate90H8Core.tagLabel111_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host111 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags111_3, Erdos23Certificate90H8Core.tagOK111_3, Erdos23Certificate90H8Core.tagLabel111_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host111 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags111_4, Erdos23Certificate90H8Core.tagOK111_4, Erdos23Certificate90H8Core.tagLabel111_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host111 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags111_5, Erdos23Certificate90H8Core.tagOK111_5, Erdos23Certificate90H8Core.tagLabel111_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host111 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags111_6, Erdos23Certificate90H8Core.tagOK111_6, Erdos23Certificate90H8Core.tagLabel111_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host111 = -1176094903555829814036480000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host111 tags4 tags5).trans Erdos23Certificate90H8Core.number111_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host111 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host111 Erdos23Certificate90H8Core.tags111_5 Erdos23Certificate90H8Core.tagOK111_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host111 tags5).trans (hs.trans Erdos23Certificate90H8Core.number111_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host111 = -8302514212985028628838400000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host111 tags6).trans Erdos23Certificate90H8Core.number111_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host111 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host111 tags6).trans Erdos23Certificate90H8Core.number111_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host111 = 2261910256286586625843200000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host111 tags6).trans Erdos23Certificate90H8Core.number111_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host111 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host111 tags6).trans Erdos23Certificate90H8Core.number111_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host111 = -88032655296585741772800000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host111 tags6).trans Erdos23Certificate90H8Core.number111_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host111 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host111 tags6).trans Erdos23Certificate90H8Core.number111_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host111 = 10668488464290454024550400000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host111 tags6).trans Erdos23Certificate90H8Core.number111_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host111 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host111 Erdos23Certificate90H8Core.tags111_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host111 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number111_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host111 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host111 Erdos23Certificate90H8Core.tags111_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host111 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number111_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host111 = -114342704970570030044623615746048000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host111 Erdos23Certificate90H8Core.tags111_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host111 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number111_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host111 = -11233985850378698705745909979978137600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host111 Erdos23Certificate90H8Core.tags111_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host111 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number111_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host111 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host111 Erdos23Certificate90H8Core.tags111_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host111 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number111_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host111 = -320058430496695567886886156953088000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host111 Erdos23Certificate90H8Core.tags111_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host111 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number111_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host111 = 3510392913932813595444474321808896000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host111 Erdos23Certificate90H8Core.tags111_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host111 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number111_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host111 = 114563342486753836483363018315776000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host111 Erdos23Certificate90H8Core.tags111_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host111 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number111_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host111 = 324116103890769556141205917511270400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host111 Erdos23Certificate90H8Core.tags111_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host111 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number111_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host111 = 52999733015215913462520092790528000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host111 Erdos23Certificate90H8Core.tags111_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host111 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number111_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host111 = 141048216221868351063753437011968000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host111 Erdos23Certificate90H8Core.tags111_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host111 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number111_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host111 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host111 = 4161246817142718516271838113746720000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost111
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host111 = -262910416228069064344851492115200 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host111).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked112 : score (matrix 8 0x100313) < 0 := by
  have padded : Erdos23Certificate90H8Core.host112 = matrix 8 0x100313 :=
    Erdos23Certificate90H8.padded_eq 0x100313 Erdos23Certificate90H8Core.padding112 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host112 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host112 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags112_2, Erdos23Certificate90H8Core.tagOK112_2, Erdos23Certificate90H8Core.tagLabel112_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host112 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags112_3, Erdos23Certificate90H8Core.tagOK112_3, Erdos23Certificate90H8Core.tagLabel112_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host112 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags112_4, Erdos23Certificate90H8Core.tagOK112_4, Erdos23Certificate90H8Core.tagLabel112_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host112 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags112_5, Erdos23Certificate90H8Core.tagOK112_5, Erdos23Certificate90H8Core.tagLabel112_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host112 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags112_6, Erdos23Certificate90H8Core.tagOK112_6, Erdos23Certificate90H8Core.tagLabel112_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host112 = -937363540194519777884160000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host112 tags4 tags5).trans Erdos23Certificate90H8Core.number112_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host112 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host112 Erdos23Certificate90H8Core.tags112_5 Erdos23Certificate90H8Core.tagOK112_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host112 tags5).trans (hs.trans Erdos23Certificate90H8Core.number112_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host112 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host112 tags6).trans Erdos23Certificate90H8Core.number112_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host112 = 3583678674830443651123200000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host112 tags6).trans Erdos23Certificate90H8Core.number112_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host112 = 1309542075258309588326400000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host112 tags6).trans Erdos23Certificate90H8Core.number112_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host112 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host112 tags6).trans Erdos23Certificate90H8Core.number112_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host112 = -22439696448149306726400000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host112 tags6).trans Erdos23Certificate90H8Core.number112_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host112 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host112 tags6).trans Erdos23Certificate90H8Core.number112_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host112 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host112 tags6).trans Erdos23Certificate90H8Core.number112_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host112 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host112 Erdos23Certificate90H8Core.tags112_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host112 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number112_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host112 = 393624287473557751449794831112652800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host112 Erdos23Certificate90H8Core.tags112_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host112 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number112_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host112 = -114342704970570030044623615746048000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host112 Erdos23Certificate90H8Core.tags112_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host112 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number112_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host112 = -6301187417068870382038860176420352000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host112 Erdos23Certificate90H8Core.tags112_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host112 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number112_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host112 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host112 Erdos23Certificate90H8Core.tags112_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host112 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number112_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host112 = -320058430496695567886886156953088000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host112 Erdos23Certificate90H8Core.tags112_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host112 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number112_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host112 = 1095792067581977001298355105644339200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host112 Erdos23Certificate90H8Core.tags112_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host112 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number112_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host112 = -150324350465835041193350520640819200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host112 Erdos23Certificate90H8Core.tags112_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host112 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number112_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host112 = -144020512625046517023362749216358400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host112 Erdos23Certificate90H8Core.tags112_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host112 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number112_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host112 = -87242006267062773066018318772224000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host112 Erdos23Certificate90H8Core.tags112_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host112 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number112_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host112 = -352653086608985416192684793929728000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host112 Erdos23Certificate90H8Core.tags112_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host112 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number112_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host112 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host112 = 2046731212630676498436139672471968000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost112
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host112 = -263427370770321422456722449657600 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host112).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked113 : score (matrix 8 0x300313) < 0 := by
  have padded : Erdos23Certificate90H8Core.host113 = matrix 8 0x300313 :=
    Erdos23Certificate90H8.padded_eq 0x300313 Erdos23Certificate90H8Core.padding113 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host113 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host113 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags113_2, Erdos23Certificate90H8Core.tagOK113_2, Erdos23Certificate90H8Core.tagLabel113_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host113 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags113_3, Erdos23Certificate90H8Core.tagOK113_3, Erdos23Certificate90H8Core.tagLabel113_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host113 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags113_4, Erdos23Certificate90H8Core.tagOK113_4, Erdos23Certificate90H8Core.tagLabel113_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host113 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags113_5, Erdos23Certificate90H8Core.tagOK113_5, Erdos23Certificate90H8Core.tagLabel113_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host113 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags113_6, Erdos23Certificate90H8Core.tagOK113_6, Erdos23Certificate90H8Core.tagLabel113_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host113 = -826793695870849540399104000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host113 tags4 tags5).trans Erdos23Certificate90H8Core.number113_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host113 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host113 Erdos23Certificate90H8Core.tags113_5 Erdos23Certificate90H8Core.tagOK113_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host113 tags5).trans (hs.trans Erdos23Certificate90H8Core.number113_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host113 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host113 tags6).trans Erdos23Certificate90H8Core.number113_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host113 = -1713478934855790485909846917825536000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host113 tags6).trans Erdos23Certificate90H8Core.number113_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host113 = 1075445742072107142696960000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host113 tags6).trans Erdos23Certificate90H8Core.number113_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host113 = -606032766857256598351629901209600000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host113 tags6).trans Erdos23Certificate90H8Core.number113_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host113 = 1226360240201191898880000000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host113 tags6).trans Erdos23Certificate90H8Core.number113_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host113 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host113 tags6).trans Erdos23Certificate90H8Core.number113_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host113 = -169789114966832990576640000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host113 tags6).trans Erdos23Certificate90H8Core.number113_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host113 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host113 Erdos23Certificate90H8Core.tags113_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host113 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number113_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host113 = 915099429146213899760239332777093120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host113 Erdos23Certificate90H8Core.tags113_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host113 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number113_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host113 = -49930709756861499506157237814886400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host113 Erdos23Certificate90H8Core.tags113_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host113 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number113_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host113 = -557055638419954473829621488868392960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host113 Erdos23Certificate90H8Core.tags113_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host113 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number113_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host113 = -129125640406285065650665928108175360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host113 Erdos23Certificate90H8Core.tags113_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host113 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number113_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host113 = -142698325644549345683469339909734400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host113 Erdos23Certificate90H8Core.tags113_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host113 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number113_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host113 = 660170336848274031167596833707765760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host113 Erdos23Certificate90H8Core.tags113_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host113 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number113_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host113 = -435523595687824525945502852251238400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host113 Erdos23Certificate90H8Core.tags113_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host113 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number113_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host113 = 5950698920770616705587403386859520 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host113 Erdos23Certificate90H8Core.tags113_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host113 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number113_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host113 = -27898098397084426117344690555187200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host113 Erdos23Certificate90H8Core.tags113_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host113 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number113_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host113 = -282620541219299075795018849486438400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host113 Erdos23Certificate90H8Core.tags113_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host113 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number113_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host113 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host113 = 1057657262402517738719609600325561600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost113
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host113 = -263352491512699835008035831909120 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host113).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked114 : score (matrix 8 0x4100313) < 0 := by
  have padded : Erdos23Certificate90H8Core.host114 = matrix 8 0x4100313 :=
    Erdos23Certificate90H8.padded_eq 0x4100313 Erdos23Certificate90H8Core.padding114 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host114 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host114 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags114_2, Erdos23Certificate90H8Core.tagOK114_2, Erdos23Certificate90H8Core.tagLabel114_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host114 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags114_3, Erdos23Certificate90H8Core.tagOK114_3, Erdos23Certificate90H8Core.tagLabel114_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host114 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags114_4, Erdos23Certificate90H8Core.tagOK114_4, Erdos23Certificate90H8Core.tagLabel114_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host114 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags114_5, Erdos23Certificate90H8Core.tagOK114_5, Erdos23Certificate90H8Core.tagLabel114_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host114 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags114_6, Erdos23Certificate90H8Core.tagOK114_6, Erdos23Certificate90H8Core.tagLabel114_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host114 = -1829492838362020171253760000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host114 tags4 tags5).trans Erdos23Certificate90H8Core.number114_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host114 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host114 Erdos23Certificate90H8Core.tags114_5 Erdos23Certificate90H8Core.tagOK114_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host114 tags5).trans (hs.trans Erdos23Certificate90H8Core.number114_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host114 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host114 tags6).trans Erdos23Certificate90H8Core.number114_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host114 = -250020100783139631436800000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host114 tags6).trans Erdos23Certificate90H8Core.number114_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host114 = 6196270059887441193657462535741440000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host114 tags6).trans Erdos23Certificate90H8Core.number114_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host114 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host114 tags6).trans Erdos23Certificate90H8Core.number114_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host114 = 43153262400287128320000000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host114 tags6).trans Erdos23Certificate90H8Core.number114_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host114 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host114 tags6).trans Erdos23Certificate90H8Core.number114_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host114 = 30229481424052393167694141440000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host114 tags6).trans Erdos23Certificate90H8Core.number114_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host114 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host114 Erdos23Certificate90H8Core.tags114_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host114 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number114_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host114 = -249812617126321671569709238965657600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host114 Erdos23Certificate90H8Core.tags114_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host114 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number114_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host114 = -108173295167816044880519766073344000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host114 Erdos23Certificate90H8Core.tags114_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host114 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number114_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host114 = -2594669085963149763443713393354444800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host114 Erdos23Certificate90H8Core.tags114_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host114 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number114_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host114 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host114 Erdos23Certificate90H8Core.tags114_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host114 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number114_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host114 = -320058430496695567886886156953088000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host114 Erdos23Certificate90H8Core.tags114_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host114 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number114_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host114 = -2361958861111604228147612844726374400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host114 Erdos23Certificate90H8Core.tags114_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host114 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number114_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host114 = -364830392581235839482219937822003200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host114 Erdos23Certificate90H8Core.tags114_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host114 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number114_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host114 = -75528572480905299852728747997235200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host114 Erdos23Certificate90H8Core.tags114_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host114 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number114_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host114 = -48676824112723791557860695969792000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host114 Erdos23Certificate90H8Core.tags114_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host114 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number114_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host114 = 350773942269904077281821751992320000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host114 Erdos23Certificate90H8Core.tags114_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host114 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number114_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host114 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host114 = 1612730735144600960409918275473056000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost114
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host114 = -262789001954597449440524513683200 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host114).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
