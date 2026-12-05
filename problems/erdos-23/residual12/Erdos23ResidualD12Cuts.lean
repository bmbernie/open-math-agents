import Erdos23ResidualD12CutsReplay1
import Erdos23ResidualD12CutsReplay2
import Erdos23ResidualD12CutsReplay3
import Erdos23ResidualD12CutsReplay4
import Erdos23ResidualD12CutsReplay5
import Erdos23ResidualD12CutsReplay6
import Erdos23ResidualD12CutsReplay7
import Erdos23ResidualD12CutsReplay8
import Erdos23ResidualD12CutsReplay9
import Erdos23ResidualD12CutsReplay10
import Erdos23ResidualD12CutsReplay11
import Erdos23ResidualD12CutsReplay12
import Erdos23ResidualD12CutsReplay13
import Erdos23ResidualD12CutsReplay14
import Erdos23ResidualD12CutsReplay15
import Erdos23ResidualD12CutsReplay16
import Erdos23ResidualD12CutsReplay17
import Erdos23ResidualD12CutsReplay18
import Erdos23ResidualD12CutsReplay19
import Erdos23ResidualD12CutsReplay20
import Erdos23ResidualD12CutsReplay21
import Erdos23ResidualD12CutsReplay22
import Erdos23ResidualD12CutsReplay23
import Erdos23ResidualD12CutsReplay24
import Erdos23ResidualD12CutsReplay25
import Erdos23ResidualD12CutsReplay26
import Erdos23ResidualD12CutsReplay27
import Erdos23ResidualD12CutsReplay28
import Erdos23ResidualD12CutsReplay29

namespace Erdos23Residual25D12
open Erdos23Enumeration Erdos23Profile
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option maxErrors 8

private theorem checkedCuts_use {begin count : ℕ} (h : checkCutWindow begin count = true)
    (i : Fin masks12.size) (hi : begin ≤ i.val ∧ i.val < begin + count) :
    verifies 0 117 12 26 masks12[i.val] (cutArgs i.val).2 (cutArgs i.val).1 := by
  have h' := List.all_eq_true.1 h i.val (List.mem_range'_1.2 hi)
  simpa only [masks12, GraphWordTable.word_eq_getElem] using verifies_of_verifiesTwelve h'
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checkedCuts : ∀ i : Fin masks12.size, verifies 0 117 12 26 masks12[i.val] (cutArgs i.val).2 (cutArgs i.val).1 := by
  intro i
  have count : table12.count = 5511 := rfl
  have hi : i.val < 5511 := by
    simpa only [masks12, GraphWordTable.size_maskArray, count] using i.isLt
  by_cases h2752 : i.val < 2752
  · by_cases h1376 : i.val < 1376
    · by_cases h688 : i.val < 688
      · by_cases h336 : i.val < 336
        · by_cases h160 : i.val < 160
          · by_cases h80 : i.val < 80
            · by_cases h32 : i.val < 32
              · by_cases h16 : i.val < 16
                · exact checkedCuts_use checkedCuts_0 i ⟨by omega, by omega⟩
                · exact checkedCuts_use checkedCuts_1 i ⟨by omega, by omega⟩
              · by_cases h48 : i.val < 48
                · exact checkedCuts_use checkedCuts_2 i ⟨by omega, by omega⟩
                · by_cases h64 : i.val < 64
                  · exact checkedCuts_use checkedCuts_3 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_4 i ⟨by omega, by omega⟩
            · by_cases h112 : i.val < 112
              · by_cases h96 : i.val < 96
                · exact checkedCuts_use checkedCuts_5 i ⟨by omega, by omega⟩
                · exact checkedCuts_use checkedCuts_6 i ⟨by omega, by omega⟩
              · by_cases h128 : i.val < 128
                · exact checkedCuts_use checkedCuts_7 i ⟨by omega, by omega⟩
                · by_cases h144 : i.val < 144
                  · exact checkedCuts_use checkedCuts_8 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_9 i ⟨by omega, by omega⟩
          · by_cases h240 : i.val < 240
            · by_cases h192 : i.val < 192
              · by_cases h176 : i.val < 176
                · exact checkedCuts_use checkedCuts_10 i ⟨by omega, by omega⟩
                · exact checkedCuts_use checkedCuts_11 i ⟨by omega, by omega⟩
              · by_cases h208 : i.val < 208
                · exact checkedCuts_use checkedCuts_12 i ⟨by omega, by omega⟩
                · by_cases h224 : i.val < 224
                  · exact checkedCuts_use checkedCuts_13 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_14 i ⟨by omega, by omega⟩
            · by_cases h288 : i.val < 288
              · by_cases h256 : i.val < 256
                · exact checkedCuts_use checkedCuts_15 i ⟨by omega, by omega⟩
                · by_cases h272 : i.val < 272
                  · exact checkedCuts_use checkedCuts_16 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_17 i ⟨by omega, by omega⟩
              · by_cases h304 : i.val < 304
                · exact checkedCuts_use checkedCuts_18 i ⟨by omega, by omega⟩
                · by_cases h320 : i.val < 320
                  · exact checkedCuts_use checkedCuts_19 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_20 i ⟨by omega, by omega⟩
        · by_cases h512 : i.val < 512
          · by_cases h416 : i.val < 416
            · by_cases h368 : i.val < 368
              · by_cases h352 : i.val < 352
                · exact checkedCuts_use checkedCuts_21 i ⟨by omega, by omega⟩
                · exact checkedCuts_use checkedCuts_22 i ⟨by omega, by omega⟩
              · by_cases h384 : i.val < 384
                · exact checkedCuts_use checkedCuts_23 i ⟨by omega, by omega⟩
                · by_cases h400 : i.val < 400
                  · exact checkedCuts_use checkedCuts_24 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_25 i ⟨by omega, by omega⟩
            · by_cases h464 : i.val < 464
              · by_cases h432 : i.val < 432
                · exact checkedCuts_use checkedCuts_26 i ⟨by omega, by omega⟩
                · by_cases h448 : i.val < 448
                  · exact checkedCuts_use checkedCuts_27 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_28 i ⟨by omega, by omega⟩
              · by_cases h480 : i.val < 480
                · exact checkedCuts_use checkedCuts_29 i ⟨by omega, by omega⟩
                · by_cases h496 : i.val < 496
                  · exact checkedCuts_use checkedCuts_30 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_31 i ⟨by omega, by omega⟩
          · by_cases h592 : i.val < 592
            · by_cases h544 : i.val < 544
              · by_cases h528 : i.val < 528
                · exact checkedCuts_use checkedCuts_32 i ⟨by omega, by omega⟩
                · exact checkedCuts_use checkedCuts_33 i ⟨by omega, by omega⟩
              · by_cases h560 : i.val < 560
                · exact checkedCuts_use checkedCuts_34 i ⟨by omega, by omega⟩
                · by_cases h576 : i.val < 576
                  · exact checkedCuts_use checkedCuts_35 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_36 i ⟨by omega, by omega⟩
            · by_cases h640 : i.val < 640
              · by_cases h608 : i.val < 608
                · exact checkedCuts_use checkedCuts_37 i ⟨by omega, by omega⟩
                · by_cases h624 : i.val < 624
                  · exact checkedCuts_use checkedCuts_38 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_39 i ⟨by omega, by omega⟩
              · by_cases h656 : i.val < 656
                · exact checkedCuts_use checkedCuts_40 i ⟨by omega, by omega⟩
                · by_cases h672 : i.val < 672
                  · exact checkedCuts_use checkedCuts_41 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_42 i ⟨by omega, by omega⟩
      · by_cases h1024 : i.val < 1024
        · by_cases h848 : i.val < 848
          · by_cases h768 : i.val < 768
            · by_cases h720 : i.val < 720
              · by_cases h704 : i.val < 704
                · exact checkedCuts_use checkedCuts_43 i ⟨by omega, by omega⟩
                · exact checkedCuts_use checkedCuts_44 i ⟨by omega, by omega⟩
              · by_cases h736 : i.val < 736
                · exact checkedCuts_use checkedCuts_45 i ⟨by omega, by omega⟩
                · by_cases h752 : i.val < 752
                  · exact checkedCuts_use checkedCuts_46 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_47 i ⟨by omega, by omega⟩
            · by_cases h800 : i.val < 800
              · by_cases h784 : i.val < 784
                · exact checkedCuts_use checkedCuts_48 i ⟨by omega, by omega⟩
                · exact checkedCuts_use checkedCuts_49 i ⟨by omega, by omega⟩
              · by_cases h816 : i.val < 816
                · exact checkedCuts_use checkedCuts_50 i ⟨by omega, by omega⟩
                · by_cases h832 : i.val < 832
                  · exact checkedCuts_use checkedCuts_51 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_52 i ⟨by omega, by omega⟩
          · by_cases h928 : i.val < 928
            · by_cases h880 : i.val < 880
              · by_cases h864 : i.val < 864
                · exact checkedCuts_use checkedCuts_53 i ⟨by omega, by omega⟩
                · exact checkedCuts_use checkedCuts_54 i ⟨by omega, by omega⟩
              · by_cases h896 : i.val < 896
                · exact checkedCuts_use checkedCuts_55 i ⟨by omega, by omega⟩
                · by_cases h912 : i.val < 912
                  · exact checkedCuts_use checkedCuts_56 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_57 i ⟨by omega, by omega⟩
            · by_cases h976 : i.val < 976
              · by_cases h944 : i.val < 944
                · exact checkedCuts_use checkedCuts_58 i ⟨by omega, by omega⟩
                · by_cases h960 : i.val < 960
                  · exact checkedCuts_use checkedCuts_59 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_60 i ⟨by omega, by omega⟩
              · by_cases h992 : i.val < 992
                · exact checkedCuts_use checkedCuts_61 i ⟨by omega, by omega⟩
                · by_cases h1008 : i.val < 1008
                  · exact checkedCuts_use checkedCuts_62 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_63 i ⟨by omega, by omega⟩
        · by_cases h1200 : i.val < 1200
          · by_cases h1104 : i.val < 1104
            · by_cases h1056 : i.val < 1056
              · by_cases h1040 : i.val < 1040
                · exact checkedCuts_use checkedCuts_64 i ⟨by omega, by omega⟩
                · exact checkedCuts_use checkedCuts_65 i ⟨by omega, by omega⟩
              · by_cases h1072 : i.val < 1072
                · exact checkedCuts_use checkedCuts_66 i ⟨by omega, by omega⟩
                · by_cases h1088 : i.val < 1088
                  · exact checkedCuts_use checkedCuts_67 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_68 i ⟨by omega, by omega⟩
            · by_cases h1152 : i.val < 1152
              · by_cases h1120 : i.val < 1120
                · exact checkedCuts_use checkedCuts_69 i ⟨by omega, by omega⟩
                · by_cases h1136 : i.val < 1136
                  · exact checkedCuts_use checkedCuts_70 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_71 i ⟨by omega, by omega⟩
              · by_cases h1168 : i.val < 1168
                · exact checkedCuts_use checkedCuts_72 i ⟨by omega, by omega⟩
                · by_cases h1184 : i.val < 1184
                  · exact checkedCuts_use checkedCuts_73 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_74 i ⟨by omega, by omega⟩
          · by_cases h1280 : i.val < 1280
            · by_cases h1232 : i.val < 1232
              · by_cases h1216 : i.val < 1216
                · exact checkedCuts_use checkedCuts_75 i ⟨by omega, by omega⟩
                · exact checkedCuts_use checkedCuts_76 i ⟨by omega, by omega⟩
              · by_cases h1248 : i.val < 1248
                · exact checkedCuts_use checkedCuts_77 i ⟨by omega, by omega⟩
                · by_cases h1264 : i.val < 1264
                  · exact checkedCuts_use checkedCuts_78 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_79 i ⟨by omega, by omega⟩
            · by_cases h1328 : i.val < 1328
              · by_cases h1296 : i.val < 1296
                · exact checkedCuts_use checkedCuts_80 i ⟨by omega, by omega⟩
                · by_cases h1312 : i.val < 1312
                  · exact checkedCuts_use checkedCuts_81 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_82 i ⟨by omega, by omega⟩
              · by_cases h1344 : i.val < 1344
                · exact checkedCuts_use checkedCuts_83 i ⟨by omega, by omega⟩
                · by_cases h1360 : i.val < 1360
                  · exact checkedCuts_use checkedCuts_84 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_85 i ⟨by omega, by omega⟩
    · by_cases h2064 : i.val < 2064
      · by_cases h1712 : i.val < 1712
        · by_cases h1536 : i.val < 1536
          · by_cases h1456 : i.val < 1456
            · by_cases h1408 : i.val < 1408
              · by_cases h1392 : i.val < 1392
                · exact checkedCuts_use checkedCuts_86 i ⟨by omega, by omega⟩
                · exact checkedCuts_use checkedCuts_87 i ⟨by omega, by omega⟩
              · by_cases h1424 : i.val < 1424
                · exact checkedCuts_use checkedCuts_88 i ⟨by omega, by omega⟩
                · by_cases h1440 : i.val < 1440
                  · exact checkedCuts_use checkedCuts_89 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_90 i ⟨by omega, by omega⟩
            · by_cases h1488 : i.val < 1488
              · by_cases h1472 : i.val < 1472
                · exact checkedCuts_use checkedCuts_91 i ⟨by omega, by omega⟩
                · exact checkedCuts_use checkedCuts_92 i ⟨by omega, by omega⟩
              · by_cases h1504 : i.val < 1504
                · exact checkedCuts_use checkedCuts_93 i ⟨by omega, by omega⟩
                · by_cases h1520 : i.val < 1520
                  · exact checkedCuts_use checkedCuts_94 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_95 i ⟨by omega, by omega⟩
          · by_cases h1616 : i.val < 1616
            · by_cases h1568 : i.val < 1568
              · by_cases h1552 : i.val < 1552
                · exact checkedCuts_use checkedCuts_96 i ⟨by omega, by omega⟩
                · exact checkedCuts_use checkedCuts_97 i ⟨by omega, by omega⟩
              · by_cases h1584 : i.val < 1584
                · exact checkedCuts_use checkedCuts_98 i ⟨by omega, by omega⟩
                · by_cases h1600 : i.val < 1600
                  · exact checkedCuts_use checkedCuts_99 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_100 i ⟨by omega, by omega⟩
            · by_cases h1664 : i.val < 1664
              · by_cases h1632 : i.val < 1632
                · exact checkedCuts_use checkedCuts_101 i ⟨by omega, by omega⟩
                · by_cases h1648 : i.val < 1648
                  · exact checkedCuts_use checkedCuts_102 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_103 i ⟨by omega, by omega⟩
              · by_cases h1680 : i.val < 1680
                · exact checkedCuts_use checkedCuts_104 i ⟨by omega, by omega⟩
                · by_cases h1696 : i.val < 1696
                  · exact checkedCuts_use checkedCuts_105 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_106 i ⟨by omega, by omega⟩
        · by_cases h1888 : i.val < 1888
          · by_cases h1792 : i.val < 1792
            · by_cases h1744 : i.val < 1744
              · by_cases h1728 : i.val < 1728
                · exact checkedCuts_use checkedCuts_107 i ⟨by omega, by omega⟩
                · exact checkedCuts_use checkedCuts_108 i ⟨by omega, by omega⟩
              · by_cases h1760 : i.val < 1760
                · exact checkedCuts_use checkedCuts_109 i ⟨by omega, by omega⟩
                · by_cases h1776 : i.val < 1776
                  · exact checkedCuts_use checkedCuts_110 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_111 i ⟨by omega, by omega⟩
            · by_cases h1840 : i.val < 1840
              · by_cases h1808 : i.val < 1808
                · exact checkedCuts_use checkedCuts_112 i ⟨by omega, by omega⟩
                · by_cases h1824 : i.val < 1824
                  · exact checkedCuts_use checkedCuts_113 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_114 i ⟨by omega, by omega⟩
              · by_cases h1856 : i.val < 1856
                · exact checkedCuts_use checkedCuts_115 i ⟨by omega, by omega⟩
                · by_cases h1872 : i.val < 1872
                  · exact checkedCuts_use checkedCuts_116 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_117 i ⟨by omega, by omega⟩
          · by_cases h1968 : i.val < 1968
            · by_cases h1920 : i.val < 1920
              · by_cases h1904 : i.val < 1904
                · exact checkedCuts_use checkedCuts_118 i ⟨by omega, by omega⟩
                · exact checkedCuts_use checkedCuts_119 i ⟨by omega, by omega⟩
              · by_cases h1936 : i.val < 1936
                · exact checkedCuts_use checkedCuts_120 i ⟨by omega, by omega⟩
                · by_cases h1952 : i.val < 1952
                  · exact checkedCuts_use checkedCuts_121 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_122 i ⟨by omega, by omega⟩
            · by_cases h2016 : i.val < 2016
              · by_cases h1984 : i.val < 1984
                · exact checkedCuts_use checkedCuts_123 i ⟨by omega, by omega⟩
                · by_cases h2000 : i.val < 2000
                  · exact checkedCuts_use checkedCuts_124 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_125 i ⟨by omega, by omega⟩
              · by_cases h2032 : i.val < 2032
                · exact checkedCuts_use checkedCuts_126 i ⟨by omega, by omega⟩
                · by_cases h2048 : i.val < 2048
                  · exact checkedCuts_use checkedCuts_127 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_128 i ⟨by omega, by omega⟩
      · by_cases h2400 : i.val < 2400
        · by_cases h2224 : i.val < 2224
          · by_cases h2144 : i.val < 2144
            · by_cases h2096 : i.val < 2096
              · by_cases h2080 : i.val < 2080
                · exact checkedCuts_use checkedCuts_129 i ⟨by omega, by omega⟩
                · exact checkedCuts_use checkedCuts_130 i ⟨by omega, by omega⟩
              · by_cases h2112 : i.val < 2112
                · exact checkedCuts_use checkedCuts_131 i ⟨by omega, by omega⟩
                · by_cases h2128 : i.val < 2128
                  · exact checkedCuts_use checkedCuts_132 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_133 i ⟨by omega, by omega⟩
            · by_cases h2176 : i.val < 2176
              · by_cases h2160 : i.val < 2160
                · exact checkedCuts_use checkedCuts_134 i ⟨by omega, by omega⟩
                · exact checkedCuts_use checkedCuts_135 i ⟨by omega, by omega⟩
              · by_cases h2192 : i.val < 2192
                · exact checkedCuts_use checkedCuts_136 i ⟨by omega, by omega⟩
                · by_cases h2208 : i.val < 2208
                  · exact checkedCuts_use checkedCuts_137 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_138 i ⟨by omega, by omega⟩
          · by_cases h2304 : i.val < 2304
            · by_cases h2256 : i.val < 2256
              · by_cases h2240 : i.val < 2240
                · exact checkedCuts_use checkedCuts_139 i ⟨by omega, by omega⟩
                · exact checkedCuts_use checkedCuts_140 i ⟨by omega, by omega⟩
              · by_cases h2272 : i.val < 2272
                · exact checkedCuts_use checkedCuts_141 i ⟨by omega, by omega⟩
                · by_cases h2288 : i.val < 2288
                  · exact checkedCuts_use checkedCuts_142 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_143 i ⟨by omega, by omega⟩
            · by_cases h2352 : i.val < 2352
              · by_cases h2320 : i.val < 2320
                · exact checkedCuts_use checkedCuts_144 i ⟨by omega, by omega⟩
                · by_cases h2336 : i.val < 2336
                  · exact checkedCuts_use checkedCuts_145 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_146 i ⟨by omega, by omega⟩
              · by_cases h2368 : i.val < 2368
                · exact checkedCuts_use checkedCuts_147 i ⟨by omega, by omega⟩
                · by_cases h2384 : i.val < 2384
                  · exact checkedCuts_use checkedCuts_148 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_149 i ⟨by omega, by omega⟩
        · by_cases h2576 : i.val < 2576
          · by_cases h2480 : i.val < 2480
            · by_cases h2432 : i.val < 2432
              · by_cases h2416 : i.val < 2416
                · exact checkedCuts_use checkedCuts_150 i ⟨by omega, by omega⟩
                · exact checkedCuts_use checkedCuts_151 i ⟨by omega, by omega⟩
              · by_cases h2448 : i.val < 2448
                · exact checkedCuts_use checkedCuts_152 i ⟨by omega, by omega⟩
                · by_cases h2464 : i.val < 2464
                  · exact checkedCuts_use checkedCuts_153 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_154 i ⟨by omega, by omega⟩
            · by_cases h2528 : i.val < 2528
              · by_cases h2496 : i.val < 2496
                · exact checkedCuts_use checkedCuts_155 i ⟨by omega, by omega⟩
                · by_cases h2512 : i.val < 2512
                  · exact checkedCuts_use checkedCuts_156 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_157 i ⟨by omega, by omega⟩
              · by_cases h2544 : i.val < 2544
                · exact checkedCuts_use checkedCuts_158 i ⟨by omega, by omega⟩
                · by_cases h2560 : i.val < 2560
                  · exact checkedCuts_use checkedCuts_159 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_160 i ⟨by omega, by omega⟩
          · by_cases h2656 : i.val < 2656
            · by_cases h2608 : i.val < 2608
              · by_cases h2592 : i.val < 2592
                · exact checkedCuts_use checkedCuts_161 i ⟨by omega, by omega⟩
                · exact checkedCuts_use checkedCuts_162 i ⟨by omega, by omega⟩
              · by_cases h2624 : i.val < 2624
                · exact checkedCuts_use checkedCuts_163 i ⟨by omega, by omega⟩
                · by_cases h2640 : i.val < 2640
                  · exact checkedCuts_use checkedCuts_164 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_165 i ⟨by omega, by omega⟩
            · by_cases h2704 : i.val < 2704
              · by_cases h2672 : i.val < 2672
                · exact checkedCuts_use checkedCuts_166 i ⟨by omega, by omega⟩
                · by_cases h2688 : i.val < 2688
                  · exact checkedCuts_use checkedCuts_167 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_168 i ⟨by omega, by omega⟩
              · by_cases h2720 : i.val < 2720
                · exact checkedCuts_use checkedCuts_169 i ⟨by omega, by omega⟩
                · by_cases h2736 : i.val < 2736
                  · exact checkedCuts_use checkedCuts_170 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_171 i ⟨by omega, by omega⟩
  · by_cases h4128 : i.val < 4128
    · by_cases h3440 : i.val < 3440
      · by_cases h3088 : i.val < 3088
        · by_cases h2912 : i.val < 2912
          · by_cases h2832 : i.val < 2832
            · by_cases h2784 : i.val < 2784
              · by_cases h2768 : i.val < 2768
                · exact checkedCuts_use checkedCuts_172 i ⟨by omega, by omega⟩
                · exact checkedCuts_use checkedCuts_173 i ⟨by omega, by omega⟩
              · by_cases h2800 : i.val < 2800
                · exact checkedCuts_use checkedCuts_174 i ⟨by omega, by omega⟩
                · by_cases h2816 : i.val < 2816
                  · exact checkedCuts_use checkedCuts_175 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_176 i ⟨by omega, by omega⟩
            · by_cases h2864 : i.val < 2864
              · by_cases h2848 : i.val < 2848
                · exact checkedCuts_use checkedCuts_177 i ⟨by omega, by omega⟩
                · exact checkedCuts_use checkedCuts_178 i ⟨by omega, by omega⟩
              · by_cases h2880 : i.val < 2880
                · exact checkedCuts_use checkedCuts_179 i ⟨by omega, by omega⟩
                · by_cases h2896 : i.val < 2896
                  · exact checkedCuts_use checkedCuts_180 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_181 i ⟨by omega, by omega⟩
          · by_cases h2992 : i.val < 2992
            · by_cases h2944 : i.val < 2944
              · by_cases h2928 : i.val < 2928
                · exact checkedCuts_use checkedCuts_182 i ⟨by omega, by omega⟩
                · exact checkedCuts_use checkedCuts_183 i ⟨by omega, by omega⟩
              · by_cases h2960 : i.val < 2960
                · exact checkedCuts_use checkedCuts_184 i ⟨by omega, by omega⟩
                · by_cases h2976 : i.val < 2976
                  · exact checkedCuts_use checkedCuts_185 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_186 i ⟨by omega, by omega⟩
            · by_cases h3040 : i.val < 3040
              · by_cases h3008 : i.val < 3008
                · exact checkedCuts_use checkedCuts_187 i ⟨by omega, by omega⟩
                · by_cases h3024 : i.val < 3024
                  · exact checkedCuts_use checkedCuts_188 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_189 i ⟨by omega, by omega⟩
              · by_cases h3056 : i.val < 3056
                · exact checkedCuts_use checkedCuts_190 i ⟨by omega, by omega⟩
                · by_cases h3072 : i.val < 3072
                  · exact checkedCuts_use checkedCuts_191 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_192 i ⟨by omega, by omega⟩
        · by_cases h3264 : i.val < 3264
          · by_cases h3168 : i.val < 3168
            · by_cases h3120 : i.val < 3120
              · by_cases h3104 : i.val < 3104
                · exact checkedCuts_use checkedCuts_193 i ⟨by omega, by omega⟩
                · exact checkedCuts_use checkedCuts_194 i ⟨by omega, by omega⟩
              · by_cases h3136 : i.val < 3136
                · exact checkedCuts_use checkedCuts_195 i ⟨by omega, by omega⟩
                · by_cases h3152 : i.val < 3152
                  · exact checkedCuts_use checkedCuts_196 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_197 i ⟨by omega, by omega⟩
            · by_cases h3216 : i.val < 3216
              · by_cases h3184 : i.val < 3184
                · exact checkedCuts_use checkedCuts_198 i ⟨by omega, by omega⟩
                · by_cases h3200 : i.val < 3200
                  · exact checkedCuts_use checkedCuts_199 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_200 i ⟨by omega, by omega⟩
              · by_cases h3232 : i.val < 3232
                · exact checkedCuts_use checkedCuts_201 i ⟨by omega, by omega⟩
                · by_cases h3248 : i.val < 3248
                  · exact checkedCuts_use checkedCuts_202 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_203 i ⟨by omega, by omega⟩
          · by_cases h3344 : i.val < 3344
            · by_cases h3296 : i.val < 3296
              · by_cases h3280 : i.val < 3280
                · exact checkedCuts_use checkedCuts_204 i ⟨by omega, by omega⟩
                · exact checkedCuts_use checkedCuts_205 i ⟨by omega, by omega⟩
              · by_cases h3312 : i.val < 3312
                · exact checkedCuts_use checkedCuts_206 i ⟨by omega, by omega⟩
                · by_cases h3328 : i.val < 3328
                  · exact checkedCuts_use checkedCuts_207 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_208 i ⟨by omega, by omega⟩
            · by_cases h3392 : i.val < 3392
              · by_cases h3360 : i.val < 3360
                · exact checkedCuts_use checkedCuts_209 i ⟨by omega, by omega⟩
                · by_cases h3376 : i.val < 3376
                  · exact checkedCuts_use checkedCuts_210 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_211 i ⟨by omega, by omega⟩
              · by_cases h3408 : i.val < 3408
                · exact checkedCuts_use checkedCuts_212 i ⟨by omega, by omega⟩
                · by_cases h3424 : i.val < 3424
                  · exact checkedCuts_use checkedCuts_213 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_214 i ⟨by omega, by omega⟩
      · by_cases h3776 : i.val < 3776
        · by_cases h3600 : i.val < 3600
          · by_cases h3520 : i.val < 3520
            · by_cases h3472 : i.val < 3472
              · by_cases h3456 : i.val < 3456
                · exact checkedCuts_use checkedCuts_215 i ⟨by omega, by omega⟩
                · exact checkedCuts_use checkedCuts_216 i ⟨by omega, by omega⟩
              · by_cases h3488 : i.val < 3488
                · exact checkedCuts_use checkedCuts_217 i ⟨by omega, by omega⟩
                · by_cases h3504 : i.val < 3504
                  · exact checkedCuts_use checkedCuts_218 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_219 i ⟨by omega, by omega⟩
            · by_cases h3552 : i.val < 3552
              · by_cases h3536 : i.val < 3536
                · exact checkedCuts_use checkedCuts_220 i ⟨by omega, by omega⟩
                · exact checkedCuts_use checkedCuts_221 i ⟨by omega, by omega⟩
              · by_cases h3568 : i.val < 3568
                · exact checkedCuts_use checkedCuts_222 i ⟨by omega, by omega⟩
                · by_cases h3584 : i.val < 3584
                  · exact checkedCuts_use checkedCuts_223 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_224 i ⟨by omega, by omega⟩
          · by_cases h3680 : i.val < 3680
            · by_cases h3632 : i.val < 3632
              · by_cases h3616 : i.val < 3616
                · exact checkedCuts_use checkedCuts_225 i ⟨by omega, by omega⟩
                · exact checkedCuts_use checkedCuts_226 i ⟨by omega, by omega⟩
              · by_cases h3648 : i.val < 3648
                · exact checkedCuts_use checkedCuts_227 i ⟨by omega, by omega⟩
                · by_cases h3664 : i.val < 3664
                  · exact checkedCuts_use checkedCuts_228 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_229 i ⟨by omega, by omega⟩
            · by_cases h3728 : i.val < 3728
              · by_cases h3696 : i.val < 3696
                · exact checkedCuts_use checkedCuts_230 i ⟨by omega, by omega⟩
                · by_cases h3712 : i.val < 3712
                  · exact checkedCuts_use checkedCuts_231 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_232 i ⟨by omega, by omega⟩
              · by_cases h3744 : i.val < 3744
                · exact checkedCuts_use checkedCuts_233 i ⟨by omega, by omega⟩
                · by_cases h3760 : i.val < 3760
                  · exact checkedCuts_use checkedCuts_234 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_235 i ⟨by omega, by omega⟩
        · by_cases h3952 : i.val < 3952
          · by_cases h3856 : i.val < 3856
            · by_cases h3808 : i.val < 3808
              · by_cases h3792 : i.val < 3792
                · exact checkedCuts_use checkedCuts_236 i ⟨by omega, by omega⟩
                · exact checkedCuts_use checkedCuts_237 i ⟨by omega, by omega⟩
              · by_cases h3824 : i.val < 3824
                · exact checkedCuts_use checkedCuts_238 i ⟨by omega, by omega⟩
                · by_cases h3840 : i.val < 3840
                  · exact checkedCuts_use checkedCuts_239 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_240 i ⟨by omega, by omega⟩
            · by_cases h3904 : i.val < 3904
              · by_cases h3872 : i.val < 3872
                · exact checkedCuts_use checkedCuts_241 i ⟨by omega, by omega⟩
                · by_cases h3888 : i.val < 3888
                  · exact checkedCuts_use checkedCuts_242 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_243 i ⟨by omega, by omega⟩
              · by_cases h3920 : i.val < 3920
                · exact checkedCuts_use checkedCuts_244 i ⟨by omega, by omega⟩
                · by_cases h3936 : i.val < 3936
                  · exact checkedCuts_use checkedCuts_245 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_246 i ⟨by omega, by omega⟩
          · by_cases h4032 : i.val < 4032
            · by_cases h3984 : i.val < 3984
              · by_cases h3968 : i.val < 3968
                · exact checkedCuts_use checkedCuts_247 i ⟨by omega, by omega⟩
                · exact checkedCuts_use checkedCuts_248 i ⟨by omega, by omega⟩
              · by_cases h4000 : i.val < 4000
                · exact checkedCuts_use checkedCuts_249 i ⟨by omega, by omega⟩
                · by_cases h4016 : i.val < 4016
                  · exact checkedCuts_use checkedCuts_250 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_251 i ⟨by omega, by omega⟩
            · by_cases h4080 : i.val < 4080
              · by_cases h4048 : i.val < 4048
                · exact checkedCuts_use checkedCuts_252 i ⟨by omega, by omega⟩
                · by_cases h4064 : i.val < 4064
                  · exact checkedCuts_use checkedCuts_253 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_254 i ⟨by omega, by omega⟩
              · by_cases h4096 : i.val < 4096
                · exact checkedCuts_use checkedCuts_255 i ⟨by omega, by omega⟩
                · by_cases h4112 : i.val < 4112
                  · exact checkedCuts_use checkedCuts_256 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_257 i ⟨by omega, by omega⟩
    · by_cases h4816 : i.val < 4816
      · by_cases h4464 : i.val < 4464
        · by_cases h4288 : i.val < 4288
          · by_cases h4208 : i.val < 4208
            · by_cases h4160 : i.val < 4160
              · by_cases h4144 : i.val < 4144
                · exact checkedCuts_use checkedCuts_258 i ⟨by omega, by omega⟩
                · exact checkedCuts_use checkedCuts_259 i ⟨by omega, by omega⟩
              · by_cases h4176 : i.val < 4176
                · exact checkedCuts_use checkedCuts_260 i ⟨by omega, by omega⟩
                · by_cases h4192 : i.val < 4192
                  · exact checkedCuts_use checkedCuts_261 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_262 i ⟨by omega, by omega⟩
            · by_cases h4240 : i.val < 4240
              · by_cases h4224 : i.val < 4224
                · exact checkedCuts_use checkedCuts_263 i ⟨by omega, by omega⟩
                · exact checkedCuts_use checkedCuts_264 i ⟨by omega, by omega⟩
              · by_cases h4256 : i.val < 4256
                · exact checkedCuts_use checkedCuts_265 i ⟨by omega, by omega⟩
                · by_cases h4272 : i.val < 4272
                  · exact checkedCuts_use checkedCuts_266 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_267 i ⟨by omega, by omega⟩
          · by_cases h4368 : i.val < 4368
            · by_cases h4320 : i.val < 4320
              · by_cases h4304 : i.val < 4304
                · exact checkedCuts_use checkedCuts_268 i ⟨by omega, by omega⟩
                · exact checkedCuts_use checkedCuts_269 i ⟨by omega, by omega⟩
              · by_cases h4336 : i.val < 4336
                · exact checkedCuts_use checkedCuts_270 i ⟨by omega, by omega⟩
                · by_cases h4352 : i.val < 4352
                  · exact checkedCuts_use checkedCuts_271 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_272 i ⟨by omega, by omega⟩
            · by_cases h4416 : i.val < 4416
              · by_cases h4384 : i.val < 4384
                · exact checkedCuts_use checkedCuts_273 i ⟨by omega, by omega⟩
                · by_cases h4400 : i.val < 4400
                  · exact checkedCuts_use checkedCuts_274 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_275 i ⟨by omega, by omega⟩
              · by_cases h4432 : i.val < 4432
                · exact checkedCuts_use checkedCuts_276 i ⟨by omega, by omega⟩
                · by_cases h4448 : i.val < 4448
                  · exact checkedCuts_use checkedCuts_277 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_278 i ⟨by omega, by omega⟩
        · by_cases h4640 : i.val < 4640
          · by_cases h4544 : i.val < 4544
            · by_cases h4496 : i.val < 4496
              · by_cases h4480 : i.val < 4480
                · exact checkedCuts_use checkedCuts_279 i ⟨by omega, by omega⟩
                · exact checkedCuts_use checkedCuts_280 i ⟨by omega, by omega⟩
              · by_cases h4512 : i.val < 4512
                · exact checkedCuts_use checkedCuts_281 i ⟨by omega, by omega⟩
                · by_cases h4528 : i.val < 4528
                  · exact checkedCuts_use checkedCuts_282 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_283 i ⟨by omega, by omega⟩
            · by_cases h4592 : i.val < 4592
              · by_cases h4560 : i.val < 4560
                · exact checkedCuts_use checkedCuts_284 i ⟨by omega, by omega⟩
                · by_cases h4576 : i.val < 4576
                  · exact checkedCuts_use checkedCuts_285 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_286 i ⟨by omega, by omega⟩
              · by_cases h4608 : i.val < 4608
                · exact checkedCuts_use checkedCuts_287 i ⟨by omega, by omega⟩
                · by_cases h4624 : i.val < 4624
                  · exact checkedCuts_use checkedCuts_288 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_289 i ⟨by omega, by omega⟩
          · by_cases h4720 : i.val < 4720
            · by_cases h4672 : i.val < 4672
              · by_cases h4656 : i.val < 4656
                · exact checkedCuts_use checkedCuts_290 i ⟨by omega, by omega⟩
                · exact checkedCuts_use checkedCuts_291 i ⟨by omega, by omega⟩
              · by_cases h4688 : i.val < 4688
                · exact checkedCuts_use checkedCuts_292 i ⟨by omega, by omega⟩
                · by_cases h4704 : i.val < 4704
                  · exact checkedCuts_use checkedCuts_293 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_294 i ⟨by omega, by omega⟩
            · by_cases h4768 : i.val < 4768
              · by_cases h4736 : i.val < 4736
                · exact checkedCuts_use checkedCuts_295 i ⟨by omega, by omega⟩
                · by_cases h4752 : i.val < 4752
                  · exact checkedCuts_use checkedCuts_296 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_297 i ⟨by omega, by omega⟩
              · by_cases h4784 : i.val < 4784
                · exact checkedCuts_use checkedCuts_298 i ⟨by omega, by omega⟩
                · by_cases h4800 : i.val < 4800
                  · exact checkedCuts_use checkedCuts_299 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_300 i ⟨by omega, by omega⟩
      · by_cases h5168 : i.val < 5168
        · by_cases h4992 : i.val < 4992
          · by_cases h4896 : i.val < 4896
            · by_cases h4848 : i.val < 4848
              · by_cases h4832 : i.val < 4832
                · exact checkedCuts_use checkedCuts_301 i ⟨by omega, by omega⟩
                · exact checkedCuts_use checkedCuts_302 i ⟨by omega, by omega⟩
              · by_cases h4864 : i.val < 4864
                · exact checkedCuts_use checkedCuts_303 i ⟨by omega, by omega⟩
                · by_cases h4880 : i.val < 4880
                  · exact checkedCuts_use checkedCuts_304 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_305 i ⟨by omega, by omega⟩
            · by_cases h4944 : i.val < 4944
              · by_cases h4912 : i.val < 4912
                · exact checkedCuts_use checkedCuts_306 i ⟨by omega, by omega⟩
                · by_cases h4928 : i.val < 4928
                  · exact checkedCuts_use checkedCuts_307 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_308 i ⟨by omega, by omega⟩
              · by_cases h4960 : i.val < 4960
                · exact checkedCuts_use checkedCuts_309 i ⟨by omega, by omega⟩
                · by_cases h4976 : i.val < 4976
                  · exact checkedCuts_use checkedCuts_310 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_311 i ⟨by omega, by omega⟩
          · by_cases h5072 : i.val < 5072
            · by_cases h5024 : i.val < 5024
              · by_cases h5008 : i.val < 5008
                · exact checkedCuts_use checkedCuts_312 i ⟨by omega, by omega⟩
                · exact checkedCuts_use checkedCuts_313 i ⟨by omega, by omega⟩
              · by_cases h5040 : i.val < 5040
                · exact checkedCuts_use checkedCuts_314 i ⟨by omega, by omega⟩
                · by_cases h5056 : i.val < 5056
                  · exact checkedCuts_use checkedCuts_315 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_316 i ⟨by omega, by omega⟩
            · by_cases h5120 : i.val < 5120
              · by_cases h5088 : i.val < 5088
                · exact checkedCuts_use checkedCuts_317 i ⟨by omega, by omega⟩
                · by_cases h5104 : i.val < 5104
                  · exact checkedCuts_use checkedCuts_318 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_319 i ⟨by omega, by omega⟩
              · by_cases h5136 : i.val < 5136
                · exact checkedCuts_use checkedCuts_320 i ⟨by omega, by omega⟩
                · by_cases h5152 : i.val < 5152
                  · exact checkedCuts_use checkedCuts_321 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_322 i ⟨by omega, by omega⟩
        · by_cases h5344 : i.val < 5344
          · by_cases h5248 : i.val < 5248
            · by_cases h5200 : i.val < 5200
              · by_cases h5184 : i.val < 5184
                · exact checkedCuts_use checkedCuts_323 i ⟨by omega, by omega⟩
                · exact checkedCuts_use checkedCuts_324 i ⟨by omega, by omega⟩
              · by_cases h5216 : i.val < 5216
                · exact checkedCuts_use checkedCuts_325 i ⟨by omega, by omega⟩
                · by_cases h5232 : i.val < 5232
                  · exact checkedCuts_use checkedCuts_326 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_327 i ⟨by omega, by omega⟩
            · by_cases h5296 : i.val < 5296
              · by_cases h5264 : i.val < 5264
                · exact checkedCuts_use checkedCuts_328 i ⟨by omega, by omega⟩
                · by_cases h5280 : i.val < 5280
                  · exact checkedCuts_use checkedCuts_329 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_330 i ⟨by omega, by omega⟩
              · by_cases h5312 : i.val < 5312
                · exact checkedCuts_use checkedCuts_331 i ⟨by omega, by omega⟩
                · by_cases h5328 : i.val < 5328
                  · exact checkedCuts_use checkedCuts_332 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_333 i ⟨by omega, by omega⟩
          · by_cases h5424 : i.val < 5424
            · by_cases h5376 : i.val < 5376
              · by_cases h5360 : i.val < 5360
                · exact checkedCuts_use checkedCuts_334 i ⟨by omega, by omega⟩
                · exact checkedCuts_use checkedCuts_335 i ⟨by omega, by omega⟩
              · by_cases h5392 : i.val < 5392
                · exact checkedCuts_use checkedCuts_336 i ⟨by omega, by omega⟩
                · by_cases h5408 : i.val < 5408
                  · exact checkedCuts_use checkedCuts_337 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_338 i ⟨by omega, by omega⟩
            · by_cases h5472 : i.val < 5472
              · by_cases h5440 : i.val < 5440
                · exact checkedCuts_use checkedCuts_339 i ⟨by omega, by omega⟩
                · by_cases h5456 : i.val < 5456
                  · exact checkedCuts_use checkedCuts_340 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_341 i ⟨by omega, by omega⟩
              · by_cases h5488 : i.val < 5488
                · exact checkedCuts_use checkedCuts_342 i ⟨by omega, by omega⟩
                · by_cases h5504 : i.val < 5504
                  · exact checkedCuts_use checkedCuts_343 i ⟨by omega, by omega⟩
                  · exact checkedCuts_use checkedCuts_344 i ⟨by omega, by omega⟩
theorem verified (word : ℕ) (h : word ∈ masks12.toList) :
    ∃ rows : List (Row 12 × ℕ), ∃ lower, verifies 0 117 12 26 word rows lower := by
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.1 h)
  exact ⟨_, _, checkedCuts ⟨i, hi⟩⟩

end Erdos23Residual25D12


