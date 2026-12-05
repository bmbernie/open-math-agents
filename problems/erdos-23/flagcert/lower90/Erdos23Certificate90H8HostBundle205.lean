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
import Erdos23Certificate90H8CoreHost205Pairs
import Erdos23Certificate90H8CoreHost205Grams
import Erdos23Certificate90H8WideWindow195
import Erdos23Certificate90H8CoreHost206Pairs
import Erdos23Certificate90H8CoreHost206Grams
import Erdos23Certificate90H8CoreHost207Pairs
import Erdos23Certificate90H8CoreHost207Grams
import Erdos23Certificate90H8CoreHost208Pairs
import Erdos23Certificate90H8CoreHost208Grams
import Erdos23Certificate90H8CoreHost209Pairs
import Erdos23Certificate90H8CoreHost209Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked205 : score (matrix 8 0x200c033) < 0 := by
  have padded : Erdos23Certificate90H8Core.host205 = matrix 8 0x200c033 :=
    Erdos23Certificate90H8.padded_eq 0x200c033 Erdos23Certificate90H8Core.padding205 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host205 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host205 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags205_2, Erdos23Certificate90H8Core.tagOK205_2, Erdos23Certificate90H8Core.tagLabel205_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host205 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags205_3, Erdos23Certificate90H8Core.tagOK205_3, Erdos23Certificate90H8Core.tagLabel205_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host205 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags205_4, Erdos23Certificate90H8Core.tagOK205_4, Erdos23Certificate90H8Core.tagLabel205_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host205 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags205_5, Erdos23Certificate90H8Core.tagOK205_5, Erdos23Certificate90H8Core.tagLabel205_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host205 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags205_6, Erdos23Certificate90H8Core.tagOK205_6, Erdos23Certificate90H8Core.tagLabel205_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host205 = 47366628301343940728832000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host205 tags4 tags5).trans Erdos23Certificate90H8Core.number205_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host205 = 56115672117992847360000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host205 Erdos23Certificate90H8Core.tags205_5 Erdos23Certificate90H8Core.tagOK205_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host205 tags5).trans (hs.trans Erdos23Certificate90H8Core.number205_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host205 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host205 tags6).trans Erdos23Certificate90H8Core.number205_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host205 = -904266899717883650542682477706240000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host205 tags6).trans Erdos23Certificate90H8Core.number205_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host205 = 2669561663042115728254408072209408000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host205 tags6).trans Erdos23Certificate90H8Core.number205_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host205 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host205 tags6).trans Erdos23Certificate90H8Core.number205_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host205 = -781219272985282879180156883174400000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host205 tags6).trans Erdos23Certificate90H8Core.number205_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host205 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host205 tags6).trans Erdos23Certificate90H8Core.number205_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host205 = -625487822374052828138412922343424000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host205 tags6).trans Erdos23Certificate90H8Core.number205_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host205 = 36665703423880052606097676469452800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host205 Erdos23Certificate90H8Core.tags205_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host205 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number205_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host205 = 526346863826691758192145526564638720 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host205 Erdos23Certificate90H8Core.tags205_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host205 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number205_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host205 = -15537813637860238973551960301568000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host205 symm Erdos23Certificate90H8Core.tags205_2 Erdos23Certificate90H8Core.tagOK205_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host205 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number205_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host205 = -257872478405098040157540172759326720 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host205 Erdos23Certificate90H8Core.tags205_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host205 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number205_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host205 = 100552344021473478825782363609272320 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host205 Erdos23Certificate90H8Core.tags205_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host205 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number205_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host205 = 7214027017160836858003800406732800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host205 symm Erdos23Certificate90H8Core.tags205_3 Erdos23Certificate90H8Core.tagOK205_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host205 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number205_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host205 = -318867430491198065336533355206103040 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host205 Erdos23Certificate90H8Core.tags205_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host205 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number205_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host205 = -218404734732165666945779148222996480 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host205 Erdos23Certificate90H8Core.tags205_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host205 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number205_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host205 = 47272541394078246560568426425594880 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host205 Erdos23Certificate90H8Core.tags205_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host205 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number205_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host205 = -39516836450382028497564292207104000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host205 symm Erdos23Certificate90H8Core.tags205_3 Erdos23Certificate90H8Core.tagOK205_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host205 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number205_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host205 = -79354500733343560964871427168665600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host205 symm Erdos23Certificate90H8Core.tags205_3 Erdos23Certificate90H8Core.tagOK205_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host205 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number205_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host205 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host205 = -250830683715686374623283148723673600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost205
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host205 = -263030098216443974537922128401920 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host205).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked206 : score (matrix 8 0x800c033) < 0 := by
  have padded : Erdos23Certificate90H8Core.host206 = matrix 8 0x800c033 :=
    Erdos23Certificate90H8.padded_eq 0x800c033 Erdos23Certificate90H8Core.padding206 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host206 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host206 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags206_2, Erdos23Certificate90H8Core.tagOK206_2, Erdos23Certificate90H8Core.tagLabel206_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host206 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags206_3, Erdos23Certificate90H8Core.tagOK206_3, Erdos23Certificate90H8Core.tagLabel206_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host206 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags206_4, Erdos23Certificate90H8Core.tagOK206_4, Erdos23Certificate90H8Core.tagLabel206_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host206 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags206_5, Erdos23Certificate90H8Core.tagOK206_5, Erdos23Certificate90H8Core.tagLabel206_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host206 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags206_6, Erdos23Certificate90H8Core.tagOK206_6, Erdos23Certificate90H8Core.tagLabel206_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host206 = 129269576400199780672512000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host206 tags4 tags5).trans Erdos23Certificate90H8Core.number206_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host206 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host206 Erdos23Certificate90H8Core.tags206_5 Erdos23Certificate90H8Core.tagOK206_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host206 tags5).trans (hs.trans Erdos23Certificate90H8Core.number206_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host206 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host206 tags6).trans Erdos23Certificate90H8Core.number206_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host206 = -1374558830218118058252189987368448000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host206 tags6).trans Erdos23Certificate90H8Core.number206_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host206 = -113540874481278467298876534193152000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host206 tags6).trans Erdos23Certificate90H8Core.number206_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host206 = 2549446193602941926461079719256064000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host206 tags6).trans Erdos23Certificate90H8Core.number206_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host206 = 2707850468118829051444136357509632000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host206 tags6).trans Erdos23Certificate90H8Core.number206_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host206 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host206 tags6).trans Erdos23Certificate90H8Core.number206_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host206 = -69837113942491145564160000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host206 tags6).trans Erdos23Certificate90H8Core.number206_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host206 = -104587863747700223665599635046297600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host206 Erdos23Certificate90H8Core.tags206_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host206 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number206_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host206 = -111040177447951634429130373900830720 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host206 Erdos23Certificate90H8Core.tags206_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host206 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number206_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host206 = -47147390723480385862057055993856000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host206 symm Erdos23Certificate90H8Core.tags206_2 Erdos23Certificate90H8Core.tagOK206_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host206 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number206_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host206 = -646345283101065169977006336720752640 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host206 Erdos23Certificate90H8Core.tags206_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host206 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number206_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host206 = -155816044638992000749264410986618880 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host206 Erdos23Certificate90H8Core.tags206_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host206 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number206_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host206 = -65076991094789111384623542823372800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host206 symm Erdos23Certificate90H8Core.tags206_3 Erdos23Certificate90H8Core.tagOK206_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host206 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number206_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host206 = -1198601815290166122567892321991639040 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host206 Erdos23Certificate90H8Core.tags206_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host206 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number206_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host206 = -228087705589754375034271449070755840 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host206 Erdos23Certificate90H8Core.tags206_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host206 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number206_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host206 = -140524646733716875743909574271539200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host206 Erdos23Certificate90H8Core.tags206_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host206 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number206_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host206 = 24558789645313538287481652182169600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host206 symm Erdos23Certificate90H8Core.tags206_3 Erdos23Certificate90H8Core.tagOK206_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host206 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number206_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host206 = -757260230723676562379839729886822400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host206 symm Erdos23Certificate90H8Core.tags206_3 Erdos23Certificate90H8Core.tagOK206_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host206 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number206_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host206 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host206 = -398963147019167155389464537723347200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost206
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host206 = -263086985062991433075761029566720 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host206).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked207 : score (matrix 8 0x84033) < 0 := by
  have padded : Erdos23Certificate90H8Core.host207 = matrix 8 0x84033 :=
    Erdos23Certificate90H8.padded_eq 0x84033 Erdos23Certificate90H8Core.padding207 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host207 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host207 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags207_2, Erdos23Certificate90H8Core.tagOK207_2, Erdos23Certificate90H8Core.tagLabel207_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host207 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags207_3, Erdos23Certificate90H8Core.tagOK207_3, Erdos23Certificate90H8Core.tagLabel207_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host207 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags207_4, Erdos23Certificate90H8Core.tagOK207_4, Erdos23Certificate90H8Core.tagLabel207_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host207 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags207_5, Erdos23Certificate90H8Core.tagOK207_5, Erdos23Certificate90H8Core.tagLabel207_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host207 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags207_6, Erdos23Certificate90H8Core.tagOK207_6, Erdos23Certificate90H8Core.tagLabel207_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host207 = 441654068699622757085184000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host207 tags4 tags5).trans Erdos23Certificate90H8Core.number207_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host207 = 129497704887675801600000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host207 Erdos23Certificate90H8Core.tags207_5 Erdos23Certificate90H8Core.tagOK207_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host207 tags5).trans (hs.trans Erdos23Certificate90H8Core.number207_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host207 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host207 tags6).trans Erdos23Certificate90H8Core.number207_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host207 = 6465844390619887825305600000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host207 tags6).trans Erdos23Certificate90H8Core.number207_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host207 = 736811878222311067051444595625984000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host207 tags6).trans Erdos23Certificate90H8Core.number207_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host207 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host207 tags6).trans Erdos23Certificate90H8Core.number207_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host207 = -811807073064155047498344866359296000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host207 tags6).trans Erdos23Certificate90H8Core.number207_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host207 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host207 tags6).trans Erdos23Certificate90H8Core.number207_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host207 = -1902056647050556637921280000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host207 tags6).trans Erdos23Certificate90H8Core.number207_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host207 = 104576146469478289157650904881152000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host207 Erdos23Certificate90H8Core.tags207_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host207 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number207_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host207 = 552204394873505063095832362287267840 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host207 Erdos23Certificate90H8Core.tags207_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host207 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number207_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host207 = -77734563514700213067708505876070400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host207 symm Erdos23Certificate90H8Core.tags207_2 Erdos23Certificate90H8Core.tagOK207_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host207 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number207_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host207 = -1445765231531796802416649948545515520 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host207 Erdos23Certificate90H8Core.tags207_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host207 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number207_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host207 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host207 Erdos23Certificate90H8Core.tags207_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host207 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number207_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host207 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host207 symm Erdos23Certificate90H8Core.tags207_3 Erdos23Certificate90H8Core.tagOK207_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host207 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number207_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host207 = -4206134496731769152141908515643146240 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host207 Erdos23Certificate90H8Core.tags207_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host207 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number207_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host207 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host207 Erdos23Certificate90H8Core.tags207_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host207 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number207_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host207 = 142416618910930163189147633996144640 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host207 Erdos23Certificate90H8Core.tags207_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host207 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number207_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host207 = 76464885875742716590844507607552000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host207 symm Erdos23Certificate90H8Core.tags207_3 Erdos23Certificate90H8Core.tagOK207_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host207 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number207_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host207 = 83086233346656602112098525125017600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host207 symm Erdos23Certificate90H8Core.tags207_3 Erdos23Certificate90H8Core.tagOK207_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host207 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number207_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host207 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host207 = -289321519317122224163452994951270400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost207
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host207 = -263209304289792021542301852180480 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host207).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked208 : score (matrix 8 0x2084033) < 0 := by
  have padded : Erdos23Certificate90H8Core.host208 = matrix 8 0x2084033 :=
    Erdos23Certificate90H8.padded_eq 0x2084033 Erdos23Certificate90H8Core.padding208 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host208 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host208 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags208_2, Erdos23Certificate90H8Core.tagOK208_2, Erdos23Certificate90H8Core.tagLabel208_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host208 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags208_3, Erdos23Certificate90H8Core.tagOK208_3, Erdos23Certificate90H8Core.tagLabel208_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host208 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags208_4, Erdos23Certificate90H8Core.tagOK208_4, Erdos23Certificate90H8Core.tagLabel208_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host208 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags208_5, Erdos23Certificate90H8Core.tagOK208_5, Erdos23Certificate90H8Core.tagLabel208_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host208 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags208_6, Erdos23Certificate90H8Core.tagOK208_6, Erdos23Certificate90H8Core.tagLabel208_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host208 = 659453844527912834813952000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host208 tags4 tags5).trans Erdos23Certificate90H8Core.number208_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host208 = 112231344235985694720000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host208 Erdos23Certificate90H8Core.tags208_5 Erdos23Certificate90H8Core.tagOK208_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host208 tags5).trans (hs.trans Erdos23Certificate90H8Core.number208_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host208 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host208 tags6).trans Erdos23Certificate90H8Core.number208_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host208 = -2521786186558903441599300702523392000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host208 tags6).trans Erdos23Certificate90H8Core.number208_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host208 = 1982433802007332792420158667345920000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host208 tags6).trans Erdos23Certificate90H8Core.number208_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host208 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host208 tags6).trans Erdos23Certificate90H8Core.number208_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host208 = 4125179202522894791122161975091200000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host208 tags6).trans Erdos23Certificate90H8Core.number208_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host208 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host208 tags6).trans Erdos23Certificate90H8Core.number208_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host208 = -1293156070163289639014400000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host208 tags6).trans Erdos23Certificate90H8Core.number208_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host208 = -145487660535637861652837106208358400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host208 Erdos23Certificate90H8Core.tags208_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host208 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number208_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host208 = -1761053063200649316832363656627363840 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host208 Erdos23Certificate90H8Core.tags208_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host208 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number208_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host208 = -10766466803199240142179212102860800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host208 symm Erdos23Certificate90H8Core.tags208_2 Erdos23Certificate90H8Core.tagOK208_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host208 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number208_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host208 = -491660647756783705208262848771358720 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host208 Erdos23Certificate90H8Core.tags208_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host208 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number208_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host208 = 746991446602416336011674800194273280 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host208 Erdos23Certificate90H8Core.tags208_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host208 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number208_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host208 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host208 symm Erdos23Certificate90H8Core.tags208_3 Erdos23Certificate90H8Core.tagOK208_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host208 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number208_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host208 = -271105529828164599508132419605790720 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host208 Erdos23Certificate90H8Core.tags208_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host208 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number208_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host208 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host208 Erdos23Certificate90H8Core.tags208_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host208 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number208_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host208 = 370922177854181231994122249875845120 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host208 Erdos23Certificate90H8Core.tags208_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host208 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number208_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host208 = -187004036747203481326205733872947200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host208 symm Erdos23Certificate90H8Core.tags208_3 Erdos23Certificate90H8Core.tagOK208_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host208 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number208_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host208 = -155198710455159266293193028521164800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host208 symm Erdos23Certificate90H8Core.tags208_3 Erdos23Certificate90H8Core.tagOK208_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host208 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number208_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host208 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host208 = -1160256837853520563785362166299328000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost208
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host208 = -263392151787434280167182025326080 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host208).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked209 : score (matrix 8 0x4084033) < 0 := by
  have padded : Erdos23Certificate90H8Core.host209 = matrix 8 0x4084033 :=
    Erdos23Certificate90H8.padded_eq 0x4084033 Erdos23Certificate90H8Core.padding209 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host209 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host209 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags209_2, Erdos23Certificate90H8Core.tagOK209_2, Erdos23Certificate90H8Core.tagLabel209_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host209 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags209_3, Erdos23Certificate90H8Core.tagOK209_3, Erdos23Certificate90H8Core.tagLabel209_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host209 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags209_4, Erdos23Certificate90H8Core.tagOK209_4, Erdos23Certificate90H8Core.tagLabel209_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host209 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags209_5, Erdos23Certificate90H8Core.tagOK209_5, Erdos23Certificate90H8Core.tagLabel209_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host209 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags209_6, Erdos23Certificate90H8Core.tagOK209_6, Erdos23Certificate90H8Core.tagLabel209_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host209 = -71589431167805313810432000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host209 tags4 tags5).trans Erdos23Certificate90H8Core.number209_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host209 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host209 Erdos23Certificate90H8Core.tags209_5 Erdos23Certificate90H8Core.tagOK209_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host209 tags5).trans (hs.trans Erdos23Certificate90H8Core.number209_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host209 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host209 tags6).trans Erdos23Certificate90H8Core.number209_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host209 = -406913695023128959733760000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host209 tags6).trans Erdos23Certificate90H8Core.number209_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host209 = 1849163500400448441814317211226112000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host209 tags6).trans Erdos23Certificate90H8Core.number209_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host209 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host209 tags6).trans Erdos23Certificate90H8Core.number209_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host209 = 25252106400981206431328217176064000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host209 tags6).trans Erdos23Certificate90H8Core.number209_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host209 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host209 tags6).trans Erdos23Certificate90H8Core.number209_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host209 = -411120947367112547080640323584000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host209 tags6).trans Erdos23Certificate90H8Core.number209_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host209 = 394419136533502662859439224800460800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host209 Erdos23Certificate90H8Core.tags209_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host209 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number209_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host209 = -216577198666925274815312472404213760 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host209 Erdos23Certificate90H8Core.tags209_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host209 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number209_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host209 = -98265251511181302284256504348672000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host209 symm Erdos23Certificate90H8Core.tags209_2 Erdos23Certificate90H8Core.tagOK209_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host209 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number209_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host209 = 939130937061526494801471988717977600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host209 Erdos23Certificate90H8Core.tags209_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host209 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number209_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host209 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host209 Erdos23Certificate90H8Core.tags209_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host209 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number209_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host209 = 15061573199844497312324054444851200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host209 symm Erdos23Certificate90H8Core.tags209_3 Erdos23Certificate90H8Core.tagOK209_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host209 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number209_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host209 = -2853638211802669662170364549361090560 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host209 Erdos23Certificate90H8Core.tags209_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host209 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number209_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host209 = 424338207053857298729776565982167040 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host209 Erdos23Certificate90H8Core.tags209_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host209 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number209_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host209 = 23527245335750512995659478110822400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host209 Erdos23Certificate90H8Core.tags209_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host209 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number209_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host209 = 16861257897553172139742562605056000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host209 symm Erdos23Certificate90H8Core.tags209_3 Erdos23Certificate90H8Core.tagOK209_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host209 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number209_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host209 = -15669166857851971525919902610227200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host209 symm Erdos23Certificate90H8Core.tags209_3 Erdos23Certificate90H8Core.tagOK209_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host209 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number209_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host209 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host209 = -24953221951551713040492779261107200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost209
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host209 = -263334045017022843559545245383680 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host209).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
