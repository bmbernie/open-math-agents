import Erdos23ResidualD12Local1
import Erdos23ResidualD12Local2
import Erdos23ResidualD12Local3
import Erdos23ResidualD12Local4
import Erdos23ResidualD12Local5
import Erdos23ResidualD12Local6
import Erdos23ResidualD12Local7
import Erdos23ResidualD12Local8
import Erdos23ResidualD12Local9
import Erdos23ResidualD12Local10
import Erdos23ResidualD12Local11
import Erdos23ResidualD12Local12
import Erdos23ResidualD12Local13
import Erdos23ResidualD12Local14
import Erdos23ResidualD12Local15
import Erdos23ResidualD12Local16
import Erdos23ResidualD12Local17
import Erdos23ResidualD12Local18
import Erdos23ResidualD12Local19
import Erdos23ResidualD12Local20
import Erdos23ResidualD12Local21
import Erdos23ResidualD12Local22
import Erdos23ResidualD12Local23
import Erdos23ResidualD12Local24
import Erdos23ResidualD12Local25
import Erdos23ResidualD12Local26
import Erdos23ResidualD12Local27
import Erdos23ResidualD12Local28
import Erdos23ResidualD12Local29
import Erdos23ResidualD12Local30
import Erdos23ResidualD12Local31
import Erdos23ResidualD12Local32
import Erdos23ResidualD12Local33
import Erdos23ResidualD12Local34
import Erdos23ResidualD12Local35
import Erdos23ResidualD12Local36
import Erdos23ResidualD12Local37
import Erdos23ResidualD12Local38
import Erdos23ResidualD12Local39
import Erdos23ResidualD12Local40
import Erdos23ResidualD12Local41
import Erdos23ResidualD12Local42
import Erdos23ResidualD12Local43
import Erdos23ResidualD12Local44
import Erdos23ResidualD12Local45
import Erdos23ResidualD12Local46
import Erdos23ResidualD12Local47
import Erdos23ResidualD12Local48
import Erdos23ResidualD12Local49
import Erdos23ResidualD12Local50
import Erdos23ResidualD12Local51
import Erdos23ResidualD12Local52
import Erdos23ResidualD12Local53
import Erdos23ResidualD12Local54
import Erdos23ResidualD12Local55
import Erdos23ResidualD12Local56
import Erdos23ResidualD12Local57
import Erdos23ResidualD12Local58
import Erdos23ResidualD12Local59
import Erdos23ResidualD12Local60
import Erdos23ResidualD12Local61
import Erdos23ResidualD12Local62
import Erdos23ResidualD12Local63
import Erdos23ResidualD12Local64
import Erdos23ResidualD12Local65
import Erdos23ResidualD12Local66
import Erdos23ResidualD12Local67
import Erdos23ResidualD12Local68
import Erdos23ResidualD12Local69
import Erdos23ResidualD12Local70
import Erdos23ResidualD12Local71
import Erdos23ResidualD12Local72
import Erdos23ResidualD12Local73
import Erdos23ResidualD12Local74
import Erdos23ResidualD12Local75
import Erdos23ResidualD12Local76
import Erdos23ResidualD12Local77
import Erdos23ResidualD12Local78
import Erdos23ResidualD12Local79
import Erdos23ResidualD12Local80
import Erdos23ResidualD12Local81
import Erdos23ResidualD12Local82
import Erdos23ResidualD12Local83
import Erdos23ResidualD12Local84
import Erdos23ResidualD12Local85
import Erdos23ResidualD12Local86
import Erdos23ResidualD12Local87
import Erdos23ResidualD12Local88
import Erdos23ResidualD12Local89
import Erdos23ResidualD12Local90
import Erdos23ResidualD12Local91
import Erdos23ResidualD12Local92
import Erdos23ResidualD12Local93
import Erdos23ResidualD12Local94
import Erdos23ResidualD12Local95
import Erdos23ResidualD12Local96
import Erdos23ResidualD12Local97
import Erdos23ResidualD12Local98
import Erdos23ResidualD12Local99

namespace Erdos23Residual25D12
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem checkedIndex (i : ℕ) (hi : i < 1188) : LocalRowAccepted (table11.word i) := by
  by_cases h0 : i < 12
  · exact localBlock0 i ⟨by omega, h0⟩
  by_cases h1 : i < 24
  · exact localBlock1 i ⟨by omega, h1⟩
  by_cases h2 : i < 36
  · exact localBlock2 i ⟨by omega, h2⟩
  by_cases h3 : i < 48
  · exact localBlock3 i ⟨by omega, h3⟩
  by_cases h4 : i < 60
  · exact localBlock4 i ⟨by omega, h4⟩
  by_cases h5 : i < 72
  · exact localBlock5 i ⟨by omega, h5⟩
  by_cases h6 : i < 84
  · exact localBlock6 i ⟨by omega, h6⟩
  by_cases h7 : i < 96
  · exact localBlock7 i ⟨by omega, h7⟩
  by_cases h8 : i < 108
  · exact localBlock8 i ⟨by omega, h8⟩
  by_cases h9 : i < 120
  · exact localBlock9 i ⟨by omega, h9⟩
  by_cases h10 : i < 132
  · exact localBlock10 i ⟨by omega, h10⟩
  by_cases h11 : i < 144
  · exact localBlock11 i ⟨by omega, h11⟩
  by_cases h12 : i < 156
  · exact localBlock12 i ⟨by omega, h12⟩
  by_cases h13 : i < 168
  · exact localBlock13 i ⟨by omega, h13⟩
  by_cases h14 : i < 180
  · exact localBlock14 i ⟨by omega, h14⟩
  by_cases h15 : i < 192
  · exact localBlock15 i ⟨by omega, h15⟩
  by_cases h16 : i < 204
  · exact localBlock16 i ⟨by omega, h16⟩
  by_cases h17 : i < 216
  · exact localBlock17 i ⟨by omega, h17⟩
  by_cases h18 : i < 228
  · exact localBlock18 i ⟨by omega, h18⟩
  by_cases h19 : i < 240
  · exact localBlock19 i ⟨by omega, h19⟩
  by_cases h20 : i < 252
  · exact localBlock20 i ⟨by omega, h20⟩
  by_cases h21 : i < 264
  · exact localBlock21 i ⟨by omega, h21⟩
  by_cases h22 : i < 276
  · exact localBlock22 i ⟨by omega, h22⟩
  by_cases h23 : i < 288
  · exact localBlock23 i ⟨by omega, h23⟩
  by_cases h24 : i < 300
  · exact localBlock24 i ⟨by omega, h24⟩
  by_cases h25 : i < 312
  · exact localBlock25 i ⟨by omega, h25⟩
  by_cases h26 : i < 324
  · exact localBlock26 i ⟨by omega, h26⟩
  by_cases h27 : i < 336
  · exact localBlock27 i ⟨by omega, h27⟩
  by_cases h28 : i < 348
  · exact localBlock28 i ⟨by omega, h28⟩
  by_cases h29 : i < 360
  · exact localBlock29 i ⟨by omega, h29⟩
  by_cases h30 : i < 372
  · exact localBlock30 i ⟨by omega, h30⟩
  by_cases h31 : i < 384
  · exact localBlock31 i ⟨by omega, h31⟩
  by_cases h32 : i < 396
  · exact localBlock32 i ⟨by omega, h32⟩
  by_cases h33 : i < 408
  · exact localBlock33 i ⟨by omega, h33⟩
  by_cases h34 : i < 420
  · exact localBlock34 i ⟨by omega, h34⟩
  by_cases h35 : i < 432
  · exact localBlock35 i ⟨by omega, h35⟩
  by_cases h36 : i < 444
  · exact localBlock36 i ⟨by omega, h36⟩
  by_cases h37 : i < 456
  · exact localBlock37 i ⟨by omega, h37⟩
  by_cases h38 : i < 468
  · exact localBlock38 i ⟨by omega, h38⟩
  by_cases h39 : i < 480
  · exact localBlock39 i ⟨by omega, h39⟩
  by_cases h40 : i < 492
  · exact localBlock40 i ⟨by omega, h40⟩
  by_cases h41 : i < 504
  · exact localBlock41 i ⟨by omega, h41⟩
  by_cases h42 : i < 516
  · exact localBlock42 i ⟨by omega, h42⟩
  by_cases h43 : i < 528
  · exact localBlock43 i ⟨by omega, h43⟩
  by_cases h44 : i < 540
  · exact localBlock44 i ⟨by omega, h44⟩
  by_cases h45 : i < 552
  · exact localBlock45 i ⟨by omega, h45⟩
  by_cases h46 : i < 564
  · exact localBlock46 i ⟨by omega, h46⟩
  by_cases h47 : i < 576
  · exact localBlock47 i ⟨by omega, h47⟩
  by_cases h48 : i < 588
  · exact localBlock48 i ⟨by omega, h48⟩
  by_cases h49 : i < 600
  · exact localBlock49 i ⟨by omega, h49⟩
  by_cases h50 : i < 612
  · exact localBlock50 i ⟨by omega, h50⟩
  by_cases h51 : i < 624
  · exact localBlock51 i ⟨by omega, h51⟩
  by_cases h52 : i < 636
  · exact localBlock52 i ⟨by omega, h52⟩
  by_cases h53 : i < 648
  · exact localBlock53 i ⟨by omega, h53⟩
  by_cases h54 : i < 660
  · exact localBlock54 i ⟨by omega, h54⟩
  by_cases h55 : i < 672
  · exact localBlock55 i ⟨by omega, h55⟩
  by_cases h56 : i < 684
  · exact localBlock56 i ⟨by omega, h56⟩
  by_cases h57 : i < 696
  · exact localBlock57 i ⟨by omega, h57⟩
  by_cases h58 : i < 708
  · exact localBlock58 i ⟨by omega, h58⟩
  by_cases h59 : i < 720
  · exact localBlock59 i ⟨by omega, h59⟩
  by_cases h60 : i < 732
  · exact localBlock60 i ⟨by omega, h60⟩
  by_cases h61 : i < 744
  · exact localBlock61 i ⟨by omega, h61⟩
  by_cases h62 : i < 756
  · exact localBlock62 i ⟨by omega, h62⟩
  by_cases h63 : i < 768
  · exact localBlock63 i ⟨by omega, h63⟩
  by_cases h64 : i < 780
  · exact localBlock64 i ⟨by omega, h64⟩
  by_cases h65 : i < 792
  · exact localBlock65 i ⟨by omega, h65⟩
  by_cases h66 : i < 804
  · exact localBlock66 i ⟨by omega, h66⟩
  by_cases h67 : i < 816
  · exact localBlock67 i ⟨by omega, h67⟩
  by_cases h68 : i < 828
  · exact localBlock68 i ⟨by omega, h68⟩
  by_cases h69 : i < 840
  · exact localBlock69 i ⟨by omega, h69⟩
  by_cases h70 : i < 852
  · exact localBlock70 i ⟨by omega, h70⟩
  by_cases h71 : i < 864
  · exact localBlock71 i ⟨by omega, h71⟩
  by_cases h72 : i < 876
  · exact localBlock72 i ⟨by omega, h72⟩
  by_cases h73 : i < 888
  · exact localBlock73 i ⟨by omega, h73⟩
  by_cases h74 : i < 900
  · exact localBlock74 i ⟨by omega, h74⟩
  by_cases h75 : i < 912
  · exact localBlock75 i ⟨by omega, h75⟩
  by_cases h76 : i < 924
  · exact localBlock76 i ⟨by omega, h76⟩
  by_cases h77 : i < 936
  · exact localBlock77 i ⟨by omega, h77⟩
  by_cases h78 : i < 948
  · exact localBlock78 i ⟨by omega, h78⟩
  by_cases h79 : i < 960
  · exact localBlock79 i ⟨by omega, h79⟩
  by_cases h80 : i < 972
  · exact localBlock80 i ⟨by omega, h80⟩
  by_cases h81 : i < 984
  · exact localBlock81 i ⟨by omega, h81⟩
  by_cases h82 : i < 996
  · exact localBlock82 i ⟨by omega, h82⟩
  by_cases h83 : i < 1008
  · exact localBlock83 i ⟨by omega, h83⟩
  by_cases h84 : i < 1020
  · exact localBlock84 i ⟨by omega, h84⟩
  by_cases h85 : i < 1032
  · exact localBlock85 i ⟨by omega, h85⟩
  by_cases h86 : i < 1044
  · exact localBlock86 i ⟨by omega, h86⟩
  by_cases h87 : i < 1056
  · exact localBlock87 i ⟨by omega, h87⟩
  by_cases h88 : i < 1068
  · exact localBlock88 i ⟨by omega, h88⟩
  by_cases h89 : i < 1080
  · exact localBlock89 i ⟨by omega, h89⟩
  by_cases h90 : i < 1092
  · exact localBlock90 i ⟨by omega, h90⟩
  by_cases h91 : i < 1104
  · exact localBlock91 i ⟨by omega, h91⟩
  by_cases h92 : i < 1116
  · exact localBlock92 i ⟨by omega, h92⟩
  by_cases h93 : i < 1128
  · exact localBlock93 i ⟨by omega, h93⟩
  by_cases h94 : i < 1140
  · exact localBlock94 i ⟨by omega, h94⟩
  by_cases h95 : i < 1152
  · exact localBlock95 i ⟨by omega, h95⟩
  by_cases h96 : i < 1164
  · exact localBlock96 i ⟨by omega, h96⟩
  by_cases h97 : i < 1176
  · exact localBlock97 i ⟨by omega, h97⟩
  exact localBlock98 i ⟨by omega, by omega⟩

theorem covered12 : Covers 12 26 masks12.toList := by
  apply covered_of_local_extensions (n := 11) (lower := 26) (by decide) covered11
  intro word hword
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.1 hword)
  simp only [masks11, GraphWordTable.word_eq_getElem]
  have count : table11.count = 1188 := rfl
  exact checkedIndex i (by simpa only [masks11, GraphWordTable.size_maskArray, count] using hi)
end Erdos23Residual25D12

