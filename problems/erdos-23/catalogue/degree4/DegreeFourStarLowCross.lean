import DegreeFourStarLowCrossEligible
import DegreeFourStarLowCrossProof
import DegreeFourStarLowCrossSelected0
import DegreeFourStarLowCrossSelected1
import DegreeFourStarLowCrossSelected2
import DegreeFourStarLowCrossSelected3
import DegreeFourStarLowCrossSelected4
import DegreeFourStarLowCrossSelected5
import DegreeFourStarLowCrossSelected6
import DegreeFourStarLowCrossSelected7
import DegreeFourStarLowCrossSelected8
import DegreeFourStarLowCrossSelected9
import DegreeFourStarLowCrossSelected10
import DegreeFourStarLowCrossSelected11
import DegreeFourStarLowCrossSelected12
import DegreeFourStarLowCrossSelected13
import DegreeFourStarLowCrossSelected14
import DegreeFourStarLowCrossSelected15
import DegreeFourStarLowCrossSelected16
import DegreeFourStarLowCrossSelected17
import DegreeFourStarLowCrossSelected18
import DegreeFourStarLowCrossSelected19
import DegreeFourStarLowCrossSelected20
import DegreeFourStarLowCrossSelected21
import DegreeFourStarLowCrossSelected22
import DegreeFourStarLowCrossSelected23
import DegreeFourStarLowCrossSelected24
import DegreeFourStarLowCrossSelected25
import DegreeFourStarLowCrossSelected26
import DegreeFourStarLowCrossSelected27
import DegreeFourStarLowCrossSelected28
import DegreeFourStarLowCrossSelected29
import DegreeFourStarLowCrossSelected30
import DegreeFourStarLowCrossSelected31
import DegreeFourStarLowCrossSelected32
import DegreeFourStarLowCrossSelected33
import DegreeFourStarLowCrossSelected34
import DegreeFourStarLowCrossSelected35
import DegreeFourStarLowCrossSelected36
import DegreeFourStarLowCrossSelected37
import DegreeFourStarLowCrossSelected38
import DegreeFourStarLowCrossSelected39
import DegreeFourStarLowCrossSelected40
import DegreeFourStarLowCrossSelected41
import DegreeFourStarLowCrossSelected42
import DegreeFourStarLowCrossSelected43
import DegreeFourStarLowCrossSelected44
import DegreeFourStarLowCrossSelected45
import DegreeFourStarLowCrossSelected46
import DegreeFourStarLowCrossSelected47
import DegreeFourStarLowCrossSelected48
import DegreeFourStarLowCrossSelected49
import DegreeFourStarLowCrossSelected50
import DegreeFourStarLowCrossSelected51
import DegreeFourStarLowCrossSelected52
import DegreeFourStarLowCrossSelected53
import DegreeFourStarLowCrossSelected54
import DegreeFourStarLowCrossSelected55
import DegreeFourStarLowCrossSelected56
import DegreeFourStarLowCrossSelected57
import DegreeFourStarLowCrossSelected58
import DegreeFourStarLowCrossSelected59
import DegreeFourStarLowCrossSelected60
import DegreeFourStarLowCrossSelected61
import DegreeFourStarLowCrossSelected62
import DegreeFourStarLowCrossSelected63
import DegreeFourStarLowCrossSelected64
import DegreeFourStarLowCrossSelected65
import DegreeFourStarLowCrossSelected66
import DegreeFourStarLowCrossSelected67
import DegreeFourStarLowCrossSelected68
import DegreeFourStarLowCrossSelected69
import DegreeFourStarLowCrossSelected70
import DegreeFourStarLowCrossSelected71
import DegreeFourStarLowCrossSelected72
import DegreeFourStarLowCrossSelected73
import DegreeFourStarLowCrossSelected74
import DegreeFourStarLowCrossSelected75
import DegreeFourStarLowCrossSelected76
import DegreeFourStarLowCrossSelected77
import DegreeFourStarLowCrossSelected78
import DegreeFourStarLowCrossSelected79
import DegreeFourStarLowCrossSelected80
import DegreeFourStarLowCrossSelected81
import DegreeFourStarLowCrossSelected82
import DegreeFourStarLowCrossSelected83
import DegreeFourStarLowCrossSelected84
import DegreeFourStarLowCrossSelected85
import DegreeFourStarLowCrossSelected86
import DegreeFourStarLowCrossSelected87
import DegreeFourStarLowCrossSelected88
import DegreeFourStarLowCrossSelected89
import DegreeFourStarLowCrossSelected90
import DegreeFourStarLowCrossSelected91
import DegreeFourStarLowCrossSelected92
import DegreeFourStarLowCrossSelected93
import DegreeFourStarLowCrossSelected94
import DegreeFourStarLowCrossSelected95
import DegreeFourStarLowCrossSelected96
import DegreeFourStarLowCrossSelected97
import DegreeFourStarLowCrossSelected98
import DegreeFourStarLowCrossSelected99
import DegreeFourStarLowCrossSelected100
import DegreeFourStarLowCrossSelected101
import DegreeFourStarLowCrossSelected102
import DegreeFourStarLowCrossSelected103
import DegreeFourStarLowCrossSelected104
import DegreeFourStarLowCrossSelected105
import DegreeFourStarLowCrossSelected106
import DegreeFourStarLowCrossSelected107
import DegreeFourStarLowCrossSelected108
import DegreeFourStarLowCrossSelected109
import DegreeFourStarLowCrossSelected110
import DegreeFourStarLowCrossSelected111
import DegreeFourStarLowCrossSelected112
import DegreeFourStarLowCrossSelected113

namespace DegreeFourStarLowCross
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage Finset

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem score_negative (word : ℕ) (hw : word ∈ degreeFourStars9.maskArray.toList)
    (shape : starExcess (matrix 9 word) 0 ≤ 2) : score word < 0 := by
  obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.1 hw)
  have hcount : j < degreeFourStars9.count := by simpa only [GraphWordTable.size_maskArray] using hj
  rw [GraphWordTable.word_eq_getElem _ j hj] at shape ⊢
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.1 (eligible_mem hcount shape))
  rw [← fastScore_eq]
  have top : i < 227 := hi
  by_cases h113 : i < 113
  · by_cases h56 : i < 56
    · by_cases h28 : i < 28
      · by_cases h14 : i < 14
        · by_cases h7 : i < 7
          · by_cases h3 : i < 3
            · by_cases h1 : i < 1
              · have hindex : i = 0 := by omega
                subst i
                exact selected0
              · by_cases h2 : i < 2
                · have hindex : i = 1 := by omega
                  subst i
                  exact selected1
                · have hindex : i = 2 := by omega
                  subst i
                  exact selected2
            · by_cases h5 : i < 5
              · by_cases h4 : i < 4
                · have hindex : i = 3 := by omega
                  subst i
                  exact selected3
                · have hindex : i = 4 := by omega
                  subst i
                  exact selected4
              · by_cases h6 : i < 6
                · have hindex : i = 5 := by omega
                  subst i
                  exact selected5
                · have hindex : i = 6 := by omega
                  subst i
                  exact selected6
          · by_cases h10 : i < 10
            · by_cases h8 : i < 8
              · have hindex : i = 7 := by omega
                subst i
                exact selected7
              · by_cases h9 : i < 9
                · have hindex : i = 8 := by omega
                  subst i
                  exact selected8
                · have hindex : i = 9 := by omega
                  subst i
                  exact selected9
            · by_cases h12 : i < 12
              · by_cases h11 : i < 11
                · have hindex : i = 10 := by omega
                  subst i
                  exact selected10
                · have hindex : i = 11 := by omega
                  subst i
                  exact selected11
              · by_cases h13 : i < 13
                · have hindex : i = 12 := by omega
                  subst i
                  exact selected12
                · have hindex : i = 13 := by omega
                  subst i
                  exact selected13
        · by_cases h21 : i < 21
          · by_cases h17 : i < 17
            · by_cases h15 : i < 15
              · have hindex : i = 14 := by omega
                subst i
                exact selected14
              · by_cases h16 : i < 16
                · have hindex : i = 15 := by omega
                  subst i
                  exact selected15
                · have hindex : i = 16 := by omega
                  subst i
                  exact selected16
            · by_cases h19 : i < 19
              · by_cases h18 : i < 18
                · have hindex : i = 17 := by omega
                  subst i
                  exact selected17
                · have hindex : i = 18 := by omega
                  subst i
                  exact selected18
              · by_cases h20 : i < 20
                · have hindex : i = 19 := by omega
                  subst i
                  exact selected19
                · have hindex : i = 20 := by omega
                  subst i
                  exact selected20
          · by_cases h24 : i < 24
            · by_cases h22 : i < 22
              · have hindex : i = 21 := by omega
                subst i
                exact selected21
              · by_cases h23 : i < 23
                · have hindex : i = 22 := by omega
                  subst i
                  exact selected22
                · have hindex : i = 23 := by omega
                  subst i
                  exact selected23
            · by_cases h26 : i < 26
              · by_cases h25 : i < 25
                · have hindex : i = 24 := by omega
                  subst i
                  exact selected24
                · have hindex : i = 25 := by omega
                  subst i
                  exact selected25
              · by_cases h27 : i < 27
                · have hindex : i = 26 := by omega
                  subst i
                  exact selected26
                · have hindex : i = 27 := by omega
                  subst i
                  exact selected27
      · by_cases h42 : i < 42
        · by_cases h35 : i < 35
          · by_cases h31 : i < 31
            · by_cases h29 : i < 29
              · have hindex : i = 28 := by omega
                subst i
                exact selected28
              · by_cases h30 : i < 30
                · have hindex : i = 29 := by omega
                  subst i
                  exact selected29
                · have hindex : i = 30 := by omega
                  subst i
                  exact selected30
            · by_cases h33 : i < 33
              · by_cases h32 : i < 32
                · have hindex : i = 31 := by omega
                  subst i
                  exact selected31
                · have hindex : i = 32 := by omega
                  subst i
                  exact selected32
              · by_cases h34 : i < 34
                · have hindex : i = 33 := by omega
                  subst i
                  exact selected33
                · have hindex : i = 34 := by omega
                  subst i
                  exact selected34
          · by_cases h38 : i < 38
            · by_cases h36 : i < 36
              · have hindex : i = 35 := by omega
                subst i
                exact selected35
              · by_cases h37 : i < 37
                · have hindex : i = 36 := by omega
                  subst i
                  exact selected36
                · have hindex : i = 37 := by omega
                  subst i
                  exact selected37
            · by_cases h40 : i < 40
              · by_cases h39 : i < 39
                · have hindex : i = 38 := by omega
                  subst i
                  exact selected38
                · have hindex : i = 39 := by omega
                  subst i
                  exact selected39
              · by_cases h41 : i < 41
                · have hindex : i = 40 := by omega
                  subst i
                  exact selected40
                · have hindex : i = 41 := by omega
                  subst i
                  exact selected41
        · by_cases h49 : i < 49
          · by_cases h45 : i < 45
            · by_cases h43 : i < 43
              · have hindex : i = 42 := by omega
                subst i
                exact selected42
              · by_cases h44 : i < 44
                · have hindex : i = 43 := by omega
                  subst i
                  exact selected43
                · have hindex : i = 44 := by omega
                  subst i
                  exact selected44
            · by_cases h47 : i < 47
              · by_cases h46 : i < 46
                · have hindex : i = 45 := by omega
                  subst i
                  exact selected45
                · have hindex : i = 46 := by omega
                  subst i
                  exact selected46
              · by_cases h48 : i < 48
                · have hindex : i = 47 := by omega
                  subst i
                  exact selected47
                · have hindex : i = 48 := by omega
                  subst i
                  exact selected48
          · by_cases h52 : i < 52
            · by_cases h50 : i < 50
              · have hindex : i = 49 := by omega
                subst i
                exact selected49
              · by_cases h51 : i < 51
                · have hindex : i = 50 := by omega
                  subst i
                  exact selected50
                · have hindex : i = 51 := by omega
                  subst i
                  exact selected51
            · by_cases h54 : i < 54
              · by_cases h53 : i < 53
                · have hindex : i = 52 := by omega
                  subst i
                  exact selected52
                · have hindex : i = 53 := by omega
                  subst i
                  exact selected53
              · by_cases h55 : i < 55
                · have hindex : i = 54 := by omega
                  subst i
                  exact selected54
                · have hindex : i = 55 := by omega
                  subst i
                  exact selected55
    · by_cases h84 : i < 84
      · by_cases h70 : i < 70
        · by_cases h63 : i < 63
          · by_cases h59 : i < 59
            · by_cases h57 : i < 57
              · have hindex : i = 56 := by omega
                subst i
                exact selected56
              · by_cases h58 : i < 58
                · have hindex : i = 57 := by omega
                  subst i
                  exact selected57
                · have hindex : i = 58 := by omega
                  subst i
                  exact selected58
            · by_cases h61 : i < 61
              · by_cases h60 : i < 60
                · have hindex : i = 59 := by omega
                  subst i
                  exact selected59
                · have hindex : i = 60 := by omega
                  subst i
                  exact selected60
              · by_cases h62 : i < 62
                · have hindex : i = 61 := by omega
                  subst i
                  exact selected61
                · have hindex : i = 62 := by omega
                  subst i
                  exact selected62
          · by_cases h66 : i < 66
            · by_cases h64 : i < 64
              · have hindex : i = 63 := by omega
                subst i
                exact selected63
              · by_cases h65 : i < 65
                · have hindex : i = 64 := by omega
                  subst i
                  exact selected64
                · have hindex : i = 65 := by omega
                  subst i
                  exact selected65
            · by_cases h68 : i < 68
              · by_cases h67 : i < 67
                · have hindex : i = 66 := by omega
                  subst i
                  exact selected66
                · have hindex : i = 67 := by omega
                  subst i
                  exact selected67
              · by_cases h69 : i < 69
                · have hindex : i = 68 := by omega
                  subst i
                  exact selected68
                · have hindex : i = 69 := by omega
                  subst i
                  exact selected69
        · by_cases h77 : i < 77
          · by_cases h73 : i < 73
            · by_cases h71 : i < 71
              · have hindex : i = 70 := by omega
                subst i
                exact selected70
              · by_cases h72 : i < 72
                · have hindex : i = 71 := by omega
                  subst i
                  exact selected71
                · have hindex : i = 72 := by omega
                  subst i
                  exact selected72
            · by_cases h75 : i < 75
              · by_cases h74 : i < 74
                · have hindex : i = 73 := by omega
                  subst i
                  exact selected73
                · have hindex : i = 74 := by omega
                  subst i
                  exact selected74
              · by_cases h76 : i < 76
                · have hindex : i = 75 := by omega
                  subst i
                  exact selected75
                · have hindex : i = 76 := by omega
                  subst i
                  exact selected76
          · by_cases h80 : i < 80
            · by_cases h78 : i < 78
              · have hindex : i = 77 := by omega
                subst i
                exact selected77
              · by_cases h79 : i < 79
                · have hindex : i = 78 := by omega
                  subst i
                  exact selected78
                · have hindex : i = 79 := by omega
                  subst i
                  exact selected79
            · by_cases h82 : i < 82
              · by_cases h81 : i < 81
                · have hindex : i = 80 := by omega
                  subst i
                  exact selected80
                · have hindex : i = 81 := by omega
                  subst i
                  exact selected81
              · by_cases h83 : i < 83
                · have hindex : i = 82 := by omega
                  subst i
                  exact selected82
                · have hindex : i = 83 := by omega
                  subst i
                  exact selected83
      · by_cases h98 : i < 98
        · by_cases h91 : i < 91
          · by_cases h87 : i < 87
            · by_cases h85 : i < 85
              · have hindex : i = 84 := by omega
                subst i
                exact selected84
              · by_cases h86 : i < 86
                · have hindex : i = 85 := by omega
                  subst i
                  exact selected85
                · have hindex : i = 86 := by omega
                  subst i
                  exact selected86
            · by_cases h89 : i < 89
              · by_cases h88 : i < 88
                · have hindex : i = 87 := by omega
                  subst i
                  exact selected87
                · have hindex : i = 88 := by omega
                  subst i
                  exact selected88
              · by_cases h90 : i < 90
                · have hindex : i = 89 := by omega
                  subst i
                  exact selected89
                · have hindex : i = 90 := by omega
                  subst i
                  exact selected90
          · by_cases h94 : i < 94
            · by_cases h92 : i < 92
              · have hindex : i = 91 := by omega
                subst i
                exact selected91
              · by_cases h93 : i < 93
                · have hindex : i = 92 := by omega
                  subst i
                  exact selected92
                · have hindex : i = 93 := by omega
                  subst i
                  exact selected93
            · by_cases h96 : i < 96
              · by_cases h95 : i < 95
                · have hindex : i = 94 := by omega
                  subst i
                  exact selected94
                · have hindex : i = 95 := by omega
                  subst i
                  exact selected95
              · by_cases h97 : i < 97
                · have hindex : i = 96 := by omega
                  subst i
                  exact selected96
                · have hindex : i = 97 := by omega
                  subst i
                  exact selected97
        · by_cases h105 : i < 105
          · by_cases h101 : i < 101
            · by_cases h99 : i < 99
              · have hindex : i = 98 := by omega
                subst i
                exact selected98
              · by_cases h100 : i < 100
                · have hindex : i = 99 := by omega
                  subst i
                  exact selected99
                · have hindex : i = 100 := by omega
                  subst i
                  exact selected100
            · by_cases h103 : i < 103
              · by_cases h102 : i < 102
                · have hindex : i = 101 := by omega
                  subst i
                  exact selected101
                · have hindex : i = 102 := by omega
                  subst i
                  exact selected102
              · by_cases h104 : i < 104
                · have hindex : i = 103 := by omega
                  subst i
                  exact selected103
                · have hindex : i = 104 := by omega
                  subst i
                  exact selected104
          · by_cases h109 : i < 109
            · by_cases h107 : i < 107
              · by_cases h106 : i < 106
                · have hindex : i = 105 := by omega
                  subst i
                  exact selected105
                · have hindex : i = 106 := by omega
                  subst i
                  exact selected106
              · by_cases h108 : i < 108
                · have hindex : i = 107 := by omega
                  subst i
                  exact selected107
                · have hindex : i = 108 := by omega
                  subst i
                  exact selected108
            · by_cases h111 : i < 111
              · by_cases h110 : i < 110
                · have hindex : i = 109 := by omega
                  subst i
                  exact selected109
                · have hindex : i = 110 := by omega
                  subst i
                  exact selected110
              · by_cases h112 : i < 112
                · have hindex : i = 111 := by omega
                  subst i
                  exact selected111
                · have hindex : i = 112 := by omega
                  subst i
                  exact selected112
  · by_cases h170 : i < 170
    · by_cases h141 : i < 141
      · by_cases h127 : i < 127
        · by_cases h120 : i < 120
          · by_cases h116 : i < 116
            · by_cases h114 : i < 114
              · have hindex : i = 113 := by omega
                subst i
                exact selected113
              · by_cases h115 : i < 115
                · have hindex : i = 114 := by omega
                  subst i
                  exact selected114
                · have hindex : i = 115 := by omega
                  subst i
                  exact selected115
            · by_cases h118 : i < 118
              · by_cases h117 : i < 117
                · have hindex : i = 116 := by omega
                  subst i
                  exact selected116
                · have hindex : i = 117 := by omega
                  subst i
                  exact selected117
              · by_cases h119 : i < 119
                · have hindex : i = 118 := by omega
                  subst i
                  exact selected118
                · have hindex : i = 119 := by omega
                  subst i
                  exact selected119
          · by_cases h123 : i < 123
            · by_cases h121 : i < 121
              · have hindex : i = 120 := by omega
                subst i
                exact selected120
              · by_cases h122 : i < 122
                · have hindex : i = 121 := by omega
                  subst i
                  exact selected121
                · have hindex : i = 122 := by omega
                  subst i
                  exact selected122
            · by_cases h125 : i < 125
              · by_cases h124 : i < 124
                · have hindex : i = 123 := by omega
                  subst i
                  exact selected123
                · have hindex : i = 124 := by omega
                  subst i
                  exact selected124
              · by_cases h126 : i < 126
                · have hindex : i = 125 := by omega
                  subst i
                  exact selected125
                · have hindex : i = 126 := by omega
                  subst i
                  exact selected126
        · by_cases h134 : i < 134
          · by_cases h130 : i < 130
            · by_cases h128 : i < 128
              · have hindex : i = 127 := by omega
                subst i
                exact selected127
              · by_cases h129 : i < 129
                · have hindex : i = 128 := by omega
                  subst i
                  exact selected128
                · have hindex : i = 129 := by omega
                  subst i
                  exact selected129
            · by_cases h132 : i < 132
              · by_cases h131 : i < 131
                · have hindex : i = 130 := by omega
                  subst i
                  exact selected130
                · have hindex : i = 131 := by omega
                  subst i
                  exact selected131
              · by_cases h133 : i < 133
                · have hindex : i = 132 := by omega
                  subst i
                  exact selected132
                · have hindex : i = 133 := by omega
                  subst i
                  exact selected133
          · by_cases h137 : i < 137
            · by_cases h135 : i < 135
              · have hindex : i = 134 := by omega
                subst i
                exact selected134
              · by_cases h136 : i < 136
                · have hindex : i = 135 := by omega
                  subst i
                  exact selected135
                · have hindex : i = 136 := by omega
                  subst i
                  exact selected136
            · by_cases h139 : i < 139
              · by_cases h138 : i < 138
                · have hindex : i = 137 := by omega
                  subst i
                  exact selected137
                · have hindex : i = 138 := by omega
                  subst i
                  exact selected138
              · by_cases h140 : i < 140
                · have hindex : i = 139 := by omega
                  subst i
                  exact selected139
                · have hindex : i = 140 := by omega
                  subst i
                  exact selected140
      · by_cases h155 : i < 155
        · by_cases h148 : i < 148
          · by_cases h144 : i < 144
            · by_cases h142 : i < 142
              · have hindex : i = 141 := by omega
                subst i
                exact selected141
              · by_cases h143 : i < 143
                · have hindex : i = 142 := by omega
                  subst i
                  exact selected142
                · have hindex : i = 143 := by omega
                  subst i
                  exact selected143
            · by_cases h146 : i < 146
              · by_cases h145 : i < 145
                · have hindex : i = 144 := by omega
                  subst i
                  exact selected144
                · have hindex : i = 145 := by omega
                  subst i
                  exact selected145
              · by_cases h147 : i < 147
                · have hindex : i = 146 := by omega
                  subst i
                  exact selected146
                · have hindex : i = 147 := by omega
                  subst i
                  exact selected147
          · by_cases h151 : i < 151
            · by_cases h149 : i < 149
              · have hindex : i = 148 := by omega
                subst i
                exact selected148
              · by_cases h150 : i < 150
                · have hindex : i = 149 := by omega
                  subst i
                  exact selected149
                · have hindex : i = 150 := by omega
                  subst i
                  exact selected150
            · by_cases h153 : i < 153
              · by_cases h152 : i < 152
                · have hindex : i = 151 := by omega
                  subst i
                  exact selected151
                · have hindex : i = 152 := by omega
                  subst i
                  exact selected152
              · by_cases h154 : i < 154
                · have hindex : i = 153 := by omega
                  subst i
                  exact selected153
                · have hindex : i = 154 := by omega
                  subst i
                  exact selected154
        · by_cases h162 : i < 162
          · by_cases h158 : i < 158
            · by_cases h156 : i < 156
              · have hindex : i = 155 := by omega
                subst i
                exact selected155
              · by_cases h157 : i < 157
                · have hindex : i = 156 := by omega
                  subst i
                  exact selected156
                · have hindex : i = 157 := by omega
                  subst i
                  exact selected157
            · by_cases h160 : i < 160
              · by_cases h159 : i < 159
                · have hindex : i = 158 := by omega
                  subst i
                  exact selected158
                · have hindex : i = 159 := by omega
                  subst i
                  exact selected159
              · by_cases h161 : i < 161
                · have hindex : i = 160 := by omega
                  subst i
                  exact selected160
                · have hindex : i = 161 := by omega
                  subst i
                  exact selected161
          · by_cases h166 : i < 166
            · by_cases h164 : i < 164
              · by_cases h163 : i < 163
                · have hindex : i = 162 := by omega
                  subst i
                  exact selected162
                · have hindex : i = 163 := by omega
                  subst i
                  exact selected163
              · by_cases h165 : i < 165
                · have hindex : i = 164 := by omega
                  subst i
                  exact selected164
                · have hindex : i = 165 := by omega
                  subst i
                  exact selected165
            · by_cases h168 : i < 168
              · by_cases h167 : i < 167
                · have hindex : i = 166 := by omega
                  subst i
                  exact selected166
                · have hindex : i = 167 := by omega
                  subst i
                  exact selected167
              · by_cases h169 : i < 169
                · have hindex : i = 168 := by omega
                  subst i
                  exact selected168
                · have hindex : i = 169 := by omega
                  subst i
                  exact selected169
    · by_cases h198 : i < 198
      · by_cases h184 : i < 184
        · by_cases h177 : i < 177
          · by_cases h173 : i < 173
            · by_cases h171 : i < 171
              · have hindex : i = 170 := by omega
                subst i
                exact selected170
              · by_cases h172 : i < 172
                · have hindex : i = 171 := by omega
                  subst i
                  exact selected171
                · have hindex : i = 172 := by omega
                  subst i
                  exact selected172
            · by_cases h175 : i < 175
              · by_cases h174 : i < 174
                · have hindex : i = 173 := by omega
                  subst i
                  exact selected173
                · have hindex : i = 174 := by omega
                  subst i
                  exact selected174
              · by_cases h176 : i < 176
                · have hindex : i = 175 := by omega
                  subst i
                  exact selected175
                · have hindex : i = 176 := by omega
                  subst i
                  exact selected176
          · by_cases h180 : i < 180
            · by_cases h178 : i < 178
              · have hindex : i = 177 := by omega
                subst i
                exact selected177
              · by_cases h179 : i < 179
                · have hindex : i = 178 := by omega
                  subst i
                  exact selected178
                · have hindex : i = 179 := by omega
                  subst i
                  exact selected179
            · by_cases h182 : i < 182
              · by_cases h181 : i < 181
                · have hindex : i = 180 := by omega
                  subst i
                  exact selected180
                · have hindex : i = 181 := by omega
                  subst i
                  exact selected181
              · by_cases h183 : i < 183
                · have hindex : i = 182 := by omega
                  subst i
                  exact selected182
                · have hindex : i = 183 := by omega
                  subst i
                  exact selected183
        · by_cases h191 : i < 191
          · by_cases h187 : i < 187
            · by_cases h185 : i < 185
              · have hindex : i = 184 := by omega
                subst i
                exact selected184
              · by_cases h186 : i < 186
                · have hindex : i = 185 := by omega
                  subst i
                  exact selected185
                · have hindex : i = 186 := by omega
                  subst i
                  exact selected186
            · by_cases h189 : i < 189
              · by_cases h188 : i < 188
                · have hindex : i = 187 := by omega
                  subst i
                  exact selected187
                · have hindex : i = 188 := by omega
                  subst i
                  exact selected188
              · by_cases h190 : i < 190
                · have hindex : i = 189 := by omega
                  subst i
                  exact selected189
                · have hindex : i = 190 := by omega
                  subst i
                  exact selected190
          · by_cases h194 : i < 194
            · by_cases h192 : i < 192
              · have hindex : i = 191 := by omega
                subst i
                exact selected191
              · by_cases h193 : i < 193
                · have hindex : i = 192 := by omega
                  subst i
                  exact selected192
                · have hindex : i = 193 := by omega
                  subst i
                  exact selected193
            · by_cases h196 : i < 196
              · by_cases h195 : i < 195
                · have hindex : i = 194 := by omega
                  subst i
                  exact selected194
                · have hindex : i = 195 := by omega
                  subst i
                  exact selected195
              · by_cases h197 : i < 197
                · have hindex : i = 196 := by omega
                  subst i
                  exact selected196
                · have hindex : i = 197 := by omega
                  subst i
                  exact selected197
      · by_cases h212 : i < 212
        · by_cases h205 : i < 205
          · by_cases h201 : i < 201
            · by_cases h199 : i < 199
              · have hindex : i = 198 := by omega
                subst i
                exact selected198
              · by_cases h200 : i < 200
                · have hindex : i = 199 := by omega
                  subst i
                  exact selected199
                · have hindex : i = 200 := by omega
                  subst i
                  exact selected200
            · by_cases h203 : i < 203
              · by_cases h202 : i < 202
                · have hindex : i = 201 := by omega
                  subst i
                  exact selected201
                · have hindex : i = 202 := by omega
                  subst i
                  exact selected202
              · by_cases h204 : i < 204
                · have hindex : i = 203 := by omega
                  subst i
                  exact selected203
                · have hindex : i = 204 := by omega
                  subst i
                  exact selected204
          · by_cases h208 : i < 208
            · by_cases h206 : i < 206
              · have hindex : i = 205 := by omega
                subst i
                exact selected205
              · by_cases h207 : i < 207
                · have hindex : i = 206 := by omega
                  subst i
                  exact selected206
                · have hindex : i = 207 := by omega
                  subst i
                  exact selected207
            · by_cases h210 : i < 210
              · by_cases h209 : i < 209
                · have hindex : i = 208 := by omega
                  subst i
                  exact selected208
                · have hindex : i = 209 := by omega
                  subst i
                  exact selected209
              · by_cases h211 : i < 211
                · have hindex : i = 210 := by omega
                  subst i
                  exact selected210
                · have hindex : i = 211 := by omega
                  subst i
                  exact selected211
        · by_cases h219 : i < 219
          · by_cases h215 : i < 215
            · by_cases h213 : i < 213
              · have hindex : i = 212 := by omega
                subst i
                exact selected212
              · by_cases h214 : i < 214
                · have hindex : i = 213 := by omega
                  subst i
                  exact selected213
                · have hindex : i = 214 := by omega
                  subst i
                  exact selected214
            · by_cases h217 : i < 217
              · by_cases h216 : i < 216
                · have hindex : i = 215 := by omega
                  subst i
                  exact selected215
                · have hindex : i = 216 := by omega
                  subst i
                  exact selected216
              · by_cases h218 : i < 218
                · have hindex : i = 217 := by omega
                  subst i
                  exact selected217
                · have hindex : i = 218 := by omega
                  subst i
                  exact selected218
          · by_cases h223 : i < 223
            · by_cases h221 : i < 221
              · by_cases h220 : i < 220
                · have hindex : i = 219 := by omega
                  subst i
                  exact selected219
                · have hindex : i = 220 := by omega
                  subst i
                  exact selected220
              · by_cases h222 : i < 222
                · have hindex : i = 221 := by omega
                  subst i
                  exact selected221
                · have hindex : i = 222 := by omega
                  subst i
                  exact selected222
            · by_cases h225 : i < 225
              · by_cases h224 : i < 224
                · have hindex : i = 223 := by omega
                  subst i
                  exact selected223
                · have hindex : i = 224 := by omega
                  subst i
                  exact selected224
              · by_cases h226 : i < 226
                · have hindex : i = 225 := by omega
                  subst i
                  exact selected225
                · have hindex : i = 226 := by omega
                  subst i
                  exact selected226

theorem lowCrossImpossible {A : AdjMatrix 25} (v : Fin 25) (bad : CutObstruction 25 95 95 A)
    (pivot : degree A v = 4) (cap : ∀ x, degree A x ≤ 9)
    (saturated : ∀ x y, x ≠ y → A x y = false → ∃ z, A x z = true ∧ A y z = true)
    (mass : starDegreeMass A v ≤ 26) : False :=
  lowCrossImpossible_of_scores score_negative v bad pivot cap saturated mass

#print axioms lowCrossImpossible

end DegreeFourStarLowCross
