import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreHost080Pairs
import Erdos23Certificate90H8CoreHost080Grams
import Erdos23Certificate90H8WideWindow075
import Erdos23Certificate90H8CoreHost081Pairs
import Erdos23Certificate90H8CoreHost081Grams
import Erdos23Certificate90H8CoreHost082Pairs
import Erdos23Certificate90H8CoreHost082Grams
import Erdos23Certificate90H8CoreHost083Pairs
import Erdos23Certificate90H8CoreHost083Grams
import Erdos23Certificate90H8CoreHost084Pairs
import Erdos23Certificate90H8CoreHost084Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked80 : score (matrix 8 0xd82113) < 0 := by
  have padded : Erdos23Certificate90H8Core.host80 = matrix 8 0xd82113 :=
    Erdos23Certificate90H8.padded_eq 0xd82113 Erdos23Certificate90H8Core.padding80 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host80 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host80 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags80_2, Erdos23Certificate90H8Core.tagOK80_2, Erdos23Certificate90H8Core.tagLabel80_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host80 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags80_3, Erdos23Certificate90H8Core.tagOK80_3, Erdos23Certificate90H8Core.tagLabel80_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host80 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags80_4, Erdos23Certificate90H8Core.tagOK80_4, Erdos23Certificate90H8Core.tagLabel80_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host80 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags80_5, Erdos23Certificate90H8Core.tagOK80_5, Erdos23Certificate90H8Core.tagLabel80_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host80 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags80_6, Erdos23Certificate90H8Core.tagOK80_6, Erdos23Certificate90H8Core.tagLabel80_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host80 = -1463266538973712181237760000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host80 tags4 tags5).trans Erdos23Certificate90H8Core.number80_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host80 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host80 Erdos23Certificate90H8Core.tags80_5 Erdos23Certificate90H8Core.tagOK80_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host80 tags5).trans (hs.trans Erdos23Certificate90H8Core.number80_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host80 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host80 tags6).trans Erdos23Certificate90H8Core.number80_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host80 = -62946305621799841973852640672768000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host80 tags6).trans Erdos23Certificate90H8Core.number80_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host80 = -242850483639946777479181821038592000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host80 tags6).trans Erdos23Certificate90H8Core.number80_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host80 = 516776371685949361029120000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host80 tags6).trans Erdos23Certificate90H8Core.number80_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host80 = -894985325825245686345143941106688000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host80 tags6).trans Erdos23Certificate90H8Core.number80_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host80 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host80 tags6).trans Erdos23Certificate90H8Core.number80_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host80 = -52777652224999246110720000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host80 tags6).trans Erdos23Certificate90H8Core.number80_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host80 = -422699801907762756735867293834649600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host80 Erdos23Certificate90H8Core.tags80_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host80 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number80_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host80 = -1273311026610570816006809487680962560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host80 Erdos23Certificate90H8Core.tags80_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host80 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number80_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host80 = -89594510157735064416630081198489600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host80 Erdos23Certificate90H8Core.tags80_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host80 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number80_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host80 = -493555226401750671800596527591997440 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host80 Erdos23Certificate90H8Core.tags80_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host80 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number80_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host80 = -268586311313390046329704797384744960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host80 Erdos23Certificate90H8Core.tags80_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host80 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number80_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host80 = -150791504330815474583388864257740800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host80 Erdos23Certificate90H8Core.tags80_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host80 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number80_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host80 = -573366226546263223301344112577208320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host80 Erdos23Certificate90H8Core.tags80_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host80 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number80_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host80 = 1476161445403455334220550493980426240 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host80 Erdos23Certificate90H8Core.tags80_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host80 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number80_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host80 = 93579347472972594664228550612428800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host80 Erdos23Certificate90H8Core.tags80_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host80 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number80_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host80 = 249859344214710449452870345478246400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host80 Erdos23Certificate90H8Core.tags80_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host80 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number80_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host80 = 384633727997834091625155885544243200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host80 Erdos23Certificate90H8Core.tags80_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host80 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number80_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host80 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host80 = 3267457764481697656707750568777228800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost80
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host80 = -262912297372298621323722951267840 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host80).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked81 : score (matrix 8 0x1982113) < 0 := by
  have padded : Erdos23Certificate90H8Core.host81 = matrix 8 0x1982113 :=
    Erdos23Certificate90H8.padded_eq 0x1982113 Erdos23Certificate90H8Core.padding81 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host81 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host81 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags81_2, Erdos23Certificate90H8Core.tagOK81_2, Erdos23Certificate90H8Core.tagLabel81_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host81 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags81_3, Erdos23Certificate90H8Core.tagOK81_3, Erdos23Certificate90H8Core.tagLabel81_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host81 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags81_4, Erdos23Certificate90H8Core.tagOK81_4, Erdos23Certificate90H8Core.tagLabel81_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host81 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags81_5, Erdos23Certificate90H8Core.tagOK81_5, Erdos23Certificate90H8Core.tagLabel81_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host81 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags81_6, Erdos23Certificate90H8Core.tagOK81_6, Erdos23Certificate90H8Core.tagLabel81_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host81 = -1398591226713441723088896000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host81 tags4 tags5).trans Erdos23Certificate90H8Core.number81_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host81 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host81 Erdos23Certificate90H8Core.tags81_5 Erdos23Certificate90H8Core.tagOK81_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host81 tags5).trans (hs.trans Erdos23Certificate90H8Core.number81_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host81 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host81 tags6).trans Erdos23Certificate90H8Core.number81_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host81 = -131806263731516404208640000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host81 tags6).trans Erdos23Certificate90H8Core.number81_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host81 = 316234842077414217323520000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host81 tags6).trans Erdos23Certificate90H8Core.number81_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host81 = 304649826103070584012800000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host81 tags6).trans Erdos23Certificate90H8Core.number81_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host81 = 2137631091025925250201600000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host81 tags6).trans Erdos23Certificate90H8Core.number81_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host81 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host81 tags6).trans Erdos23Certificate90H8Core.number81_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host81 = 378359029357045237511251783686144000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host81 tags6).trans Erdos23Certificate90H8Core.number81_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host81 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host81 Erdos23Certificate90H8Core.tags81_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host81 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number81_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host81 = -280580174839803860060145221087723520 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host81 Erdos23Certificate90H8Core.tags81_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host81 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number81_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host81 = -92958148351959564474385696884326400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host81 Erdos23Certificate90H8Core.tags81_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host81 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number81_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host81 = -701544104247883261615844975264378880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host81 Erdos23Certificate90H8Core.tags81_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host81 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number81_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host81 = -42566237336728947528508342418472960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host81 Erdos23Certificate90H8Core.tags81_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host81 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number81_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host81 = -84164367510354030867423034667827200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host81 Erdos23Certificate90H8Core.tags81_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host81 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number81_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host81 = -712945278393375722739625799810887680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host81 Erdos23Certificate90H8Core.tags81_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host81 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number81_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host81 = -592817515761488174453945717210419200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host81 Erdos23Certificate90H8Core.tags81_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host81 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number81_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host81 = 66536582426927586232984118128035840 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host81 Erdos23Certificate90H8Core.tags81_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host81 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number81_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host81 = 102568048688724161839618909218508800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host81 Erdos23Certificate90H8Core.tags81_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host81 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number81_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host81 = 169010582164160073373867445379072000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host81 Erdos23Certificate90H8Core.tags81_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host81 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number81_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host81 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host81 = 562720357773402399304053007285382400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost81
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host81 = -262957269882179237719523646892800 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host81).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked82 : score (matrix 8 0x6113) < 0 := by
  have padded : Erdos23Certificate90H8Core.host82 = matrix 8 0x6113 :=
    Erdos23Certificate90H8.padded_eq 0x6113 Erdos23Certificate90H8Core.padding82 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host82 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host82 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags82_2, Erdos23Certificate90H8Core.tagOK82_2, Erdos23Certificate90H8Core.tagLabel82_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host82 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags82_3, Erdos23Certificate90H8Core.tagOK82_3, Erdos23Certificate90H8Core.tagLabel82_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host82 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags82_4, Erdos23Certificate90H8Core.tagOK82_4, Erdos23Certificate90H8Core.tagLabel82_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host82 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags82_5, Erdos23Certificate90H8Core.tagOK82_5, Erdos23Certificate90H8Core.tagLabel82_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host82 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags82_6, Erdos23Certificate90H8Core.tagOK82_6, Erdos23Certificate90H8Core.tagLabel82_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host82 = 623593537685001076064256000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host82 tags4 tags5).trans Erdos23Certificate90H8Core.number82_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host82 = 129497704887675801600000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host82 Erdos23Certificate90H8Core.tags82_5 Erdos23Certificate90H8Core.tagOK82_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host82 tags5).trans (hs.trans Erdos23Certificate90H8Core.number82_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host82 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host82 tags6).trans Erdos23Certificate90H8Core.number82_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host82 = -2217675572066974795776000000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host82 tags6).trans Erdos23Certificate90H8Core.number82_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host82 = 2090859744080405949235200000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host82 tags6).trans Erdos23Certificate90H8Core.number82_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host82 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host82 tags6).trans Erdos23Certificate90H8Core.number82_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host82 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host82 tags6).trans Erdos23Certificate90H8Core.number82_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host82 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host82 tags6).trans Erdos23Certificate90H8Core.number82_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host82 = -2073062271289513322649600000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host82 tags6).trans Erdos23Certificate90H8Core.number82_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host82 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host82 Erdos23Certificate90H8Core.tags82_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host82 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number82_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host82 = 174242172781250868300562367435796480 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host82 Erdos23Certificate90H8Core.tags82_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host82 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number82_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host82 = -137534584346953391193612777750528000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host82 Erdos23Certificate90H8Core.tags82_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host82 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number82_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host82 = 2294085826326405780586631450563706880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host82 Erdos23Certificate90H8Core.tags82_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host82 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number82_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host82 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host82 Erdos23Certificate90H8Core.tags82_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host82 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number82_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host82 = -106191471060397646922027941014118400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host82 Erdos23Certificate90H8Core.tags82_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host82 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number82_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host82 = 509726660984168154960817382096609280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host82 Erdos23Certificate90H8Core.tags82_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host82 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number82_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host82 = -2363604197336069882991741717937274880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host82 Erdos23Certificate90H8Core.tags82_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host82 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number82_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host82 = 497786766364642083785279094345338880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host82 Erdos23Certificate90H8Core.tags82_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host82 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number82_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host82 = 34578945855591016496457222247219200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host82 Erdos23Certificate90H8Core.tags82_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host82 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number82_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host82 = 46915089120792721765320120395366400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host82 Erdos23Certificate90H8Core.tags82_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host82 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number82_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host82 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host82 = 496517590947222385868951207000524800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost82
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host82 = -264057066753200869507592617359360 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host82).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked83 : score (matrix 8 0x8006113) < 0 := by
  have padded : Erdos23Certificate90H8Core.host83 = matrix 8 0x8006113 :=
    Erdos23Certificate90H8.padded_eq 0x8006113 Erdos23Certificate90H8Core.padding83 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host83 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host83 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags83_2, Erdos23Certificate90H8Core.tagOK83_2, Erdos23Certificate90H8Core.tagLabel83_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host83 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags83_3, Erdos23Certificate90H8Core.tagOK83_3, Erdos23Certificate90H8Core.tagLabel83_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host83 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags83_4, Erdos23Certificate90H8Core.tagOK83_4, Erdos23Certificate90H8Core.tagLabel83_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host83 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags83_5, Erdos23Certificate90H8Core.tagOK83_5, Erdos23Certificate90H8Core.tagLabel83_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host83 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags83_6, Erdos23Certificate90H8Core.tagOK83_6, Erdos23Certificate90H8Core.tagLabel83_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host83 = -1203580705111479417913344000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host83 tags4 tags5).trans Erdos23Certificate90H8Core.number83_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host83 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host83 Erdos23Certificate90H8Core.tags83_5 Erdos23Certificate90H8Core.tagOK83_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host83 tags5).trans (hs.trans Erdos23Certificate90H8Core.number83_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host83 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host83 tags6).trans Erdos23Certificate90H8Core.number83_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host83 = -310346421594925881876480000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host83 tags6).trans Erdos23Certificate90H8Core.number83_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host83 = 2745432443798604288368640000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host83 tags6).trans Erdos23Certificate90H8Core.number83_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host83 = -1818098300571769795054889703628800000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host83 tags6).trans Erdos23Certificate90H8Core.number83_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host83 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host83 tags6).trans Erdos23Certificate90H8Core.number83_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host83 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host83 tags6).trans Erdos23Certificate90H8Core.number83_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host83 = 1812704055241008274329600000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host83 tags6).trans Erdos23Certificate90H8Core.number83_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host83 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host83 Erdos23Certificate90H8Core.tags83_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host83 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number83_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host83 = 1174809161520488926520115276683427840 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host83 Erdos23Certificate90H8Core.tags83_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host83 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number83_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host83 = -137534584346953391193612777750528000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host83 Erdos23Certificate90H8Core.tags83_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host83 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number83_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host83 = 676981581640545742486111589718712320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host83 Erdos23Certificate90H8Core.tags83_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host83 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number83_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host83 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host83 Erdos23Certificate90H8Core.tags83_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host83 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number83_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host83 = -106191471060397646922027941014118400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host83 Erdos23Certificate90H8Core.tags83_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host83 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number83_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host83 = 1080489036348683301431354008178442240 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host83 Erdos23Certificate90H8Core.tags83_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host83 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number83_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host83 = -2231373984592430127941974206499184640 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host83 Erdos23Certificate90H8Core.tags83_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host83 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number83_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host83 = -295403557119179697292971919490887680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host83 Erdos23Certificate90H8Core.tags83_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host83 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number83_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host83 = -32196548177988364989546626349158400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host83 Erdos23Certificate90H8Core.tags83_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host83 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number83_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host83 = -397375907604321519821118000188620800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host83 Erdos23Certificate90H8Core.tags83_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host83 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number83_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host83 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host83 = -958578117475267243809854488869811200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost83
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host83 = -263319105382553679998789210526720 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host83).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked84 : score (matrix 8 0xe113) < 0 := by
  have padded : Erdos23Certificate90H8Core.host84 = matrix 8 0xe113 :=
    Erdos23Certificate90H8.padded_eq 0xe113 Erdos23Certificate90H8Core.padding84 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host84 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host84 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags84_2, Erdos23Certificate90H8Core.tagOK84_2, Erdos23Certificate90H8Core.tagLabel84_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host84 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags84_3, Erdos23Certificate90H8Core.tagOK84_3, Erdos23Certificate90H8Core.tagLabel84_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host84 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags84_4, Erdos23Certificate90H8Core.tagOK84_4, Erdos23Certificate90H8Core.tagLabel84_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host84 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags84_5, Erdos23Certificate90H8Core.tagOK84_5, Erdos23Certificate90H8Core.tagLabel84_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host84 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags84_6, Erdos23Certificate90H8Core.tagOK84_6, Erdos23Certificate90H8Core.tagLabel84_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host84 = 1110955175154410462908416000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host84 tags4 tags5).trans Erdos23Certificate90H8Core.number84_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host84 = 56115672117992847360000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host84 Erdos23Certificate90H8Core.tags84_5 Erdos23Certificate90H8Core.tagOK84_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host84 tags5).trans (hs.trans Erdos23Certificate90H8Core.number84_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host84 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host84 tags6).trans Erdos23Certificate90H8Core.number84_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host84 = -627191202651963597204480000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host84 tags6).trans Erdos23Certificate90H8Core.number84_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host84 = 393229114042426003077120000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host84 tags6).trans Erdos23Certificate90H8Core.number84_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host84 = -297879829967446793256960000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host84 tags6).trans Erdos23Certificate90H8Core.number84_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host84 = 284376410537750018611200000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host84 tags6).trans Erdos23Certificate90H8Core.number84_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host84 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host84 tags6).trans Erdos23Certificate90H8Core.number84_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host84 = -404320954034090693698560000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host84 tags6).trans Erdos23Certificate90H8Core.number84_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host84 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host84 Erdos23Certificate90H8Core.tags84_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host84 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number84_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host84 = 384232538962600728280094002433863680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host84 Erdos23Certificate90H8Core.tags84_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host84 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number84_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host84 = -73122589133244860655146399819366400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host84 Erdos23Certificate90H8Core.tags84_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host84 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number84_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host84 = 679778402262279687953418465379676160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host84 Erdos23Certificate90H8Core.tags84_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host84 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number84_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host84 = -48988228936215571330922921020108800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host84 Erdos23Certificate90H8Core.tags84_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host84 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number84_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host84 = -19966889219098759979661154863820800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host84 Erdos23Certificate90H8Core.tags84_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host84 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number84_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host84 = 56952075030109907660563146395627520 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host84 Erdos23Certificate90H8Core.tags84_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host84 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number84_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host84 = -597931955461718746820381297330749440 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host84 Erdos23Certificate90H8Core.tags84_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host84 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number84_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host84 = -95794162943322365811763653858201600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host84 Erdos23Certificate90H8Core.tags84_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host84 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number84_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host84 = -196835636934808104758842589868288000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host84 Erdos23Certificate90H8Core.tags84_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host84 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number84_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host84 = 126934016178773468904830005601894400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host84 Erdos23Certificate90H8Core.tags84_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host84 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number84_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host84 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host84 = -730805072472397292973940616297356800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost84
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host84 = -263117467963661735017013246830080 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host84).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
