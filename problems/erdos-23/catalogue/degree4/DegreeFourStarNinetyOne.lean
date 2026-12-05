import DegreeFourStarNinetyOneProof
import DegreeFourStarNinetyOneData
import DegreeFourStarComplementHostsFast
import DegreeFourStarNinetyOneCheck0
import DegreeFourStarNinetyOneCheck1
import DegreeFourStarNinetyOneCheck2
import DegreeFourStarNinetyOneCheck3
import DegreeFourStarNinetyOneCheck4
import DegreeFourStarNinetyOneCheck5
import DegreeFourStarNinetyOneCheck6
import DegreeFourStarNinetyOneCheck7
import DegreeFourStarNinetyOneCheck8
import DegreeFourStarNinetyOneCheck9
import DegreeFourStarNinetyOneCheck10
import DegreeFourStarNinetyOneCheck11
import DegreeFourStarNinetyOneCheck12
import DegreeFourStarNinetyOneCheck13
import DegreeFourStarNinetyOneCheck14
import DegreeFourStarNinetyOneCheck15
import DegreeFourStarNinetyOneCheck16
import DegreeFourStarNinetyOneCheck17
import DegreeFourStarNinetyOneCheck18
import DegreeFourStarNinetyOneCheck19
import DegreeFourStarNinetyOneCheck20
import DegreeFourStarNinetyOneCheck21
import DegreeFourStarNinetyOneCheck22
import DegreeFourStarNinetyOneCheck23
import DegreeFourStarNinetyOneCheck24
import DegreeFourStarNinetyOneCheck25
import DegreeFourStarNinetyOneCheck26
import DegreeFourStarNinetyOneCheck27
import DegreeFourStarNinetyOneCheck28
import DegreeFourStarNinetyOneCheck29
import DegreeFourStarNinetyOneCheck30
import DegreeFourStarNinetyOneCheck31
import DegreeFourStarNinetyOneCheck32
import DegreeFourStarNinetyOneCheck33
import DegreeFourStarNinetyOneCheck34
import DegreeFourStarNinetyOneCheck35
import DegreeFourStarNinetyOneCheck36
import DegreeFourStarNinetyOneCheck37
import DegreeFourStarNinetyOneCheck38
import DegreeFourStarNinetyOneBulk39
import DegreeFourStarNinetyOneBulk42
import DegreeFourStarNinetyOneBulk46
import DegreeFourStarNinetyOneBulk50
import DegreeFourStarNinetyOneBulk54
import DegreeFourStarNinetyOneBulk58
import DegreeFourStarNinetyOneBulk62
import DegreeFourStarNinetyOneBulk66
import DegreeFourStarNinetyOneBulk70
import DegreeFourStarNinetyOneBulk74
import DegreeFourStarNinetyOneBulk78
import DegreeFourStarNinetyOneBulk82
import DegreeFourStarNinetyOneBulk86
import DegreeFourStarNinetyOneBulk90
import DegreeFourStarNinetyOneBulk94
import DegreeFourStarNinetyOneBulk98
import DegreeFourStarNinetyOneBulk102
import DegreeFourStarNinetyOneBulk106
import DegreeFourStarNinetyOneBulk110
import DegreeFourStarNinetyOneBulk114
import DegreeFourStarNinetyOneBulk118
import DegreeFourStarNinetyOneBulk122
import DegreeFourStarNinetyOneBulk126
import DegreeFourStarNinetyOneBulk129
import DegreeFourStarNinetyOneBulk130
import DegreeFourStarNinetyOneBulk134
import DegreeFourStarNinetyOneBulk138
import DegreeFourStarNinetyOneBulk142
import DegreeFourStarNinetyOneBulk146
import DegreeFourStarNinetyOneBulk150
import DegreeFourStarNinetyOneBulk154
import DegreeFourStarNinetyOneBulk158
import DegreeFourStarNinetyOneBulk162
import DegreeFourStarNinetyOneBulk166
import DegreeFourStarNinetyOneBulk170
import DegreeFourStarNinetyOneBulk174
import DegreeFourStarNinetyOneBulk178
import DegreeFourStarNinetyOneBulk182
import DegreeFourStarNinetyOneBulk186
import DegreeFourStarNinetyOneBulk190
import DegreeFourStarNinetyOneBulk194
import DegreeFourStarNinetyOneBulk198
import DegreeFourStarNinetyOneBulk202
import DegreeFourStarNinetyOneBulk206
import DegreeFourStarNinetyOneBulk210
import DegreeFourStarNinetyOneBulk214
import DegreeFourStarNinetyOneBulk218
import DegreeFourStarNinetyOneBulk222
import DegreeFourStarNinetyOneBulk226
import DegreeFourStarNinetyOneBulk230
import DegreeFourStarNinetyOneBulk234
import DegreeFourStarNinetyOneBulk238
import DegreeFourStarNinetyOneCheck242
import DegreeFourStarNinetyOneCheck243
import DegreeFourStarNinetyOneCheck244
import DegreeFourStarNinetyOneCheck245
import DegreeFourStarNinetyOneCheck246
import DegreeFourStarNinetyOneCheck247
import DegreeFourStarNinetyOneCheck248
import DegreeFourStarNinetyOneCheck249
import DegreeFourStarNinetyOneCheck250
import DegreeFourStarNinetyOneCheck251

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage DegreeFourStarComplementHosts

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem selected_scores (i : ℕ) (hi : i < 503) :
    evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex i))) < 0 := by
  have top : i < 503 := hi
  by_cases h251 : i < 251
  · by_cases h125 : i < 125
    · by_cases h62 : i < 62
      · by_cases h31 : i < 31
        · by_cases h15 : i < 15
          · by_cases h7 : i < 7
            · by_cases h3 : i < 3
              · by_cases h1 : i < 1
                · have pos : i = 0 := by omega
                  subst i
                  exact checked0
                · by_cases h2 : i < 2
                  · have pos : i = 1 := by omega
                    subst i
                    exact checked1
                  · have pos : i = 2 := by omega
                    subst i
                    exact checked2
              · by_cases h5 : i < 5
                · by_cases h4 : i < 4
                  · have pos : i = 3 := by omega
                    subst i
                    exact checked3
                  · have pos : i = 4 := by omega
                    subst i
                    exact checked4
                · by_cases h6 : i < 6
                  · have pos : i = 5 := by omega
                    subst i
                    exact checked5
                  · have pos : i = 6 := by omega
                    subst i
                    exact checked6
            · by_cases h11 : i < 11
              · by_cases h9 : i < 9
                · by_cases h8 : i < 8
                  · have pos : i = 7 := by omega
                    subst i
                    exact checked7
                  · have pos : i = 8 := by omega
                    subst i
                    exact checked8
                · by_cases h10 : i < 10
                  · have pos : i = 9 := by omega
                    subst i
                    exact checked9
                  · have pos : i = 10 := by omega
                    subst i
                    exact checked10
              · by_cases h13 : i < 13
                · by_cases h12 : i < 12
                  · have pos : i = 11 := by omega
                    subst i
                    exact checked11
                  · have pos : i = 12 := by omega
                    subst i
                    exact checked12
                · by_cases h14 : i < 14
                  · have pos : i = 13 := by omega
                    subst i
                    exact checked13
                  · have pos : i = 14 := by omega
                    subst i
                    exact checked14
          · by_cases h23 : i < 23
            · by_cases h19 : i < 19
              · by_cases h17 : i < 17
                · by_cases h16 : i < 16
                  · have pos : i = 15 := by omega
                    subst i
                    exact checked15
                  · have pos : i = 16 := by omega
                    subst i
                    exact checked16
                · by_cases h18 : i < 18
                  · have pos : i = 17 := by omega
                    subst i
                    exact checked17
                  · have pos : i = 18 := by omega
                    subst i
                    exact checked18
              · by_cases h21 : i < 21
                · by_cases h20 : i < 20
                  · have pos : i = 19 := by omega
                    subst i
                    exact checked19
                  · have pos : i = 20 := by omega
                    subst i
                    exact checked20
                · by_cases h22 : i < 22
                  · have pos : i = 21 := by omega
                    subst i
                    exact checked21
                  · have pos : i = 22 := by omega
                    subst i
                    exact checked22
            · by_cases h27 : i < 27
              · by_cases h25 : i < 25
                · by_cases h24 : i < 24
                  · have pos : i = 23 := by omega
                    subst i
                    exact checked23
                  · have pos : i = 24 := by omega
                    subst i
                    exact checked24
                · by_cases h26 : i < 26
                  · have pos : i = 25 := by omega
                    subst i
                    exact checked25
                  · have pos : i = 26 := by omega
                    subst i
                    exact checked26
              · by_cases h29 : i < 29
                · by_cases h28 : i < 28
                  · have pos : i = 27 := by omega
                    subst i
                    exact checked27
                  · have pos : i = 28 := by omega
                    subst i
                    exact checked28
                · by_cases h30 : i < 30
                  · have pos : i = 29 := by omega
                    subst i
                    exact checked29
                  · have pos : i = 30 := by omega
                    subst i
                    exact checked30
        · by_cases h46 : i < 46
          · by_cases h38 : i < 38
            · by_cases h34 : i < 34
              · by_cases h32 : i < 32
                · have pos : i = 31 := by omega
                  subst i
                  exact checked31
                · by_cases h33 : i < 33
                  · have pos : i = 32 := by omega
                    subst i
                    exact checked32
                  · have pos : i = 33 := by omega
                    subst i
                    exact checked33
              · by_cases h36 : i < 36
                · by_cases h35 : i < 35
                  · have pos : i = 34 := by omega
                    subst i
                    exact checked34
                  · have pos : i = 35 := by omega
                    subst i
                    exact checked35
                · by_cases h37 : i < 37
                  · have pos : i = 36 := by omega
                    subst i
                    exact checked36
                  · have pos : i = 37 := by omega
                    subst i
                    exact checked37
            · by_cases h42 : i < 42
              · by_cases h40 : i < 40
                · by_cases h39 : i < 39
                  · have pos : i = 38 := by omega
                    subst i
                    exact checked38
                  · have pos : i = 39 := by omega
                    subst i
                    exact checked39
                · by_cases h41 : i < 41
                  · have pos : i = 40 := by omega
                    subst i
                    exact checked40
                  · have pos : i = 41 := by omega
                    subst i
                    exact checked41
              · by_cases h44 : i < 44
                · by_cases h43 : i < 43
                  · have pos : i = 42 := by omega
                    subst i
                    exact checked42
                  · have pos : i = 43 := by omega
                    subst i
                    exact checked43
                · by_cases h45 : i < 45
                  · have pos : i = 44 := by omega
                    subst i
                    exact checked44
                  · have pos : i = 45 := by omega
                    subst i
                    exact checked45
          · by_cases h54 : i < 54
            · by_cases h50 : i < 50
              · by_cases h48 : i < 48
                · by_cases h47 : i < 47
                  · have pos : i = 46 := by omega
                    subst i
                    exact checked46
                  · have pos : i = 47 := by omega
                    subst i
                    exact checked47
                · by_cases h49 : i < 49
                  · have pos : i = 48 := by omega
                    subst i
                    exact checked48
                  · have pos : i = 49 := by omega
                    subst i
                    exact checked49
              · by_cases h52 : i < 52
                · by_cases h51 : i < 51
                  · have pos : i = 50 := by omega
                    subst i
                    exact checked50
                  · have pos : i = 51 := by omega
                    subst i
                    exact checked51
                · by_cases h53 : i < 53
                  · have pos : i = 52 := by omega
                    subst i
                    exact checked52
                  · have pos : i = 53 := by omega
                    subst i
                    exact checked53
            · by_cases h58 : i < 58
              · by_cases h56 : i < 56
                · by_cases h55 : i < 55
                  · have pos : i = 54 := by omega
                    subst i
                    exact checked54
                  · have pos : i = 55 := by omega
                    subst i
                    exact checked55
                · by_cases h57 : i < 57
                  · have pos : i = 56 := by omega
                    subst i
                    exact checked56
                  · have pos : i = 57 := by omega
                    subst i
                    exact checked57
              · by_cases h60 : i < 60
                · by_cases h59 : i < 59
                  · have pos : i = 58 := by omega
                    subst i
                    exact checked58
                  · have pos : i = 59 := by omega
                    subst i
                    exact checked59
                · by_cases h61 : i < 61
                  · have pos : i = 60 := by omega
                    subst i
                    exact checked60
                  · have pos : i = 61 := by omega
                    subst i
                    exact checked61
      · by_cases h93 : i < 93
        · by_cases h77 : i < 77
          · by_cases h69 : i < 69
            · by_cases h65 : i < 65
              · by_cases h63 : i < 63
                · have pos : i = 62 := by omega
                  subst i
                  exact checked62
                · by_cases h64 : i < 64
                  · have pos : i = 63 := by omega
                    subst i
                    exact checked63
                  · have pos : i = 64 := by omega
                    subst i
                    exact checked64
              · by_cases h67 : i < 67
                · by_cases h66 : i < 66
                  · have pos : i = 65 := by omega
                    subst i
                    exact checked65
                  · have pos : i = 66 := by omega
                    subst i
                    exact checked66
                · by_cases h68 : i < 68
                  · have pos : i = 67 := by omega
                    subst i
                    exact checked67
                  · have pos : i = 68 := by omega
                    subst i
                    exact checked68
            · by_cases h73 : i < 73
              · by_cases h71 : i < 71
                · by_cases h70 : i < 70
                  · have pos : i = 69 := by omega
                    subst i
                    exact checked69
                  · have pos : i = 70 := by omega
                    subst i
                    exact checked70
                · by_cases h72 : i < 72
                  · have pos : i = 71 := by omega
                    subst i
                    exact checked71
                  · have pos : i = 72 := by omega
                    subst i
                    exact checked72
              · by_cases h75 : i < 75
                · by_cases h74 : i < 74
                  · have pos : i = 73 := by omega
                    subst i
                    exact checked73
                  · have pos : i = 74 := by omega
                    subst i
                    exact checked74
                · by_cases h76 : i < 76
                  · have pos : i = 75 := by omega
                    subst i
                    exact checked75
                  · have pos : i = 76 := by omega
                    subst i
                    exact checked76
          · by_cases h85 : i < 85
            · by_cases h81 : i < 81
              · by_cases h79 : i < 79
                · by_cases h78 : i < 78
                  · have pos : i = 77 := by omega
                    subst i
                    exact checked77
                  · have pos : i = 78 := by omega
                    subst i
                    exact checked78
                · by_cases h80 : i < 80
                  · have pos : i = 79 := by omega
                    subst i
                    exact checked79
                  · have pos : i = 80 := by omega
                    subst i
                    exact checked80
              · by_cases h83 : i < 83
                · by_cases h82 : i < 82
                  · have pos : i = 81 := by omega
                    subst i
                    exact checked81
                  · have pos : i = 82 := by omega
                    subst i
                    exact checked82
                · by_cases h84 : i < 84
                  · have pos : i = 83 := by omega
                    subst i
                    exact checked83
                  · have pos : i = 84 := by omega
                    subst i
                    exact checked84
            · by_cases h89 : i < 89
              · by_cases h87 : i < 87
                · by_cases h86 : i < 86
                  · have pos : i = 85 := by omega
                    subst i
                    exact checked85
                  · have pos : i = 86 := by omega
                    subst i
                    exact checked86
                · by_cases h88 : i < 88
                  · have pos : i = 87 := by omega
                    subst i
                    exact checked87
                  · have pos : i = 88 := by omega
                    subst i
                    exact checked88
              · by_cases h91 : i < 91
                · by_cases h90 : i < 90
                  · have pos : i = 89 := by omega
                    subst i
                    exact checked89
                  · have pos : i = 90 := by omega
                    subst i
                    exact checked90
                · by_cases h92 : i < 92
                  · have pos : i = 91 := by omega
                    subst i
                    exact checked91
                  · have pos : i = 92 := by omega
                    subst i
                    exact checked92
        · by_cases h109 : i < 109
          · by_cases h101 : i < 101
            · by_cases h97 : i < 97
              · by_cases h95 : i < 95
                · by_cases h94 : i < 94
                  · have pos : i = 93 := by omega
                    subst i
                    exact checked93
                  · have pos : i = 94 := by omega
                    subst i
                    exact checked94
                · by_cases h96 : i < 96
                  · have pos : i = 95 := by omega
                    subst i
                    exact checked95
                  · have pos : i = 96 := by omega
                    subst i
                    exact checked96
              · by_cases h99 : i < 99
                · by_cases h98 : i < 98
                  · have pos : i = 97 := by omega
                    subst i
                    exact checked97
                  · have pos : i = 98 := by omega
                    subst i
                    exact checked98
                · by_cases h100 : i < 100
                  · have pos : i = 99 := by omega
                    subst i
                    exact checked99
                  · have pos : i = 100 := by omega
                    subst i
                    exact checked100
            · by_cases h105 : i < 105
              · by_cases h103 : i < 103
                · by_cases h102 : i < 102
                  · have pos : i = 101 := by omega
                    subst i
                    exact checked101
                  · have pos : i = 102 := by omega
                    subst i
                    exact checked102
                · by_cases h104 : i < 104
                  · have pos : i = 103 := by omega
                    subst i
                    exact checked103
                  · have pos : i = 104 := by omega
                    subst i
                    exact checked104
              · by_cases h107 : i < 107
                · by_cases h106 : i < 106
                  · have pos : i = 105 := by omega
                    subst i
                    exact checked105
                  · have pos : i = 106 := by omega
                    subst i
                    exact checked106
                · by_cases h108 : i < 108
                  · have pos : i = 107 := by omega
                    subst i
                    exact checked107
                  · have pos : i = 108 := by omega
                    subst i
                    exact checked108
          · by_cases h117 : i < 117
            · by_cases h113 : i < 113
              · by_cases h111 : i < 111
                · by_cases h110 : i < 110
                  · have pos : i = 109 := by omega
                    subst i
                    exact checked109
                  · have pos : i = 110 := by omega
                    subst i
                    exact checked110
                · by_cases h112 : i < 112
                  · have pos : i = 111 := by omega
                    subst i
                    exact checked111
                  · have pos : i = 112 := by omega
                    subst i
                    exact checked112
              · by_cases h115 : i < 115
                · by_cases h114 : i < 114
                  · have pos : i = 113 := by omega
                    subst i
                    exact checked113
                  · have pos : i = 114 := by omega
                    subst i
                    exact checked114
                · by_cases h116 : i < 116
                  · have pos : i = 115 := by omega
                    subst i
                    exact checked115
                  · have pos : i = 116 := by omega
                    subst i
                    exact checked116
            · by_cases h121 : i < 121
              · by_cases h119 : i < 119
                · by_cases h118 : i < 118
                  · have pos : i = 117 := by omega
                    subst i
                    exact checked117
                  · have pos : i = 118 := by omega
                    subst i
                    exact checked118
                · by_cases h120 : i < 120
                  · have pos : i = 119 := by omega
                    subst i
                    exact checked119
                  · have pos : i = 120 := by omega
                    subst i
                    exact checked120
              · by_cases h123 : i < 123
                · by_cases h122 : i < 122
                  · have pos : i = 121 := by omega
                    subst i
                    exact checked121
                  · have pos : i = 122 := by omega
                    subst i
                    exact checked122
                · by_cases h124 : i < 124
                  · have pos : i = 123 := by omega
                    subst i
                    exact checked123
                  · have pos : i = 124 := by omega
                    subst i
                    exact checked124
    · by_cases h188 : i < 188
      · by_cases h156 : i < 156
        · by_cases h140 : i < 140
          · by_cases h132 : i < 132
            · by_cases h128 : i < 128
              · by_cases h126 : i < 126
                · have pos : i = 125 := by omega
                  subst i
                  exact checked125
                · by_cases h127 : i < 127
                  · have pos : i = 126 := by omega
                    subst i
                    exact checked126
                  · have pos : i = 127 := by omega
                    subst i
                    exact checked127
              · by_cases h130 : i < 130
                · by_cases h129 : i < 129
                  · have pos : i = 128 := by omega
                    subst i
                    exact checked128
                  · have pos : i = 129 := by omega
                    subst i
                    exact checked129
                · by_cases h131 : i < 131
                  · have pos : i = 130 := by omega
                    subst i
                    exact checked130
                  · have pos : i = 131 := by omega
                    subst i
                    exact checked131
            · by_cases h136 : i < 136
              · by_cases h134 : i < 134
                · by_cases h133 : i < 133
                  · have pos : i = 132 := by omega
                    subst i
                    exact checked132
                  · have pos : i = 133 := by omega
                    subst i
                    exact checked133
                · by_cases h135 : i < 135
                  · have pos : i = 134 := by omega
                    subst i
                    exact checked134
                  · have pos : i = 135 := by omega
                    subst i
                    exact checked135
              · by_cases h138 : i < 138
                · by_cases h137 : i < 137
                  · have pos : i = 136 := by omega
                    subst i
                    exact checked136
                  · have pos : i = 137 := by omega
                    subst i
                    exact checked137
                · by_cases h139 : i < 139
                  · have pos : i = 138 := by omega
                    subst i
                    exact checked138
                  · have pos : i = 139 := by omega
                    subst i
                    exact checked139
          · by_cases h148 : i < 148
            · by_cases h144 : i < 144
              · by_cases h142 : i < 142
                · by_cases h141 : i < 141
                  · have pos : i = 140 := by omega
                    subst i
                    exact checked140
                  · have pos : i = 141 := by omega
                    subst i
                    exact checked141
                · by_cases h143 : i < 143
                  · have pos : i = 142 := by omega
                    subst i
                    exact checked142
                  · have pos : i = 143 := by omega
                    subst i
                    exact checked143
              · by_cases h146 : i < 146
                · by_cases h145 : i < 145
                  · have pos : i = 144 := by omega
                    subst i
                    exact checked144
                  · have pos : i = 145 := by omega
                    subst i
                    exact checked145
                · by_cases h147 : i < 147
                  · have pos : i = 146 := by omega
                    subst i
                    exact checked146
                  · have pos : i = 147 := by omega
                    subst i
                    exact checked147
            · by_cases h152 : i < 152
              · by_cases h150 : i < 150
                · by_cases h149 : i < 149
                  · have pos : i = 148 := by omega
                    subst i
                    exact checked148
                  · have pos : i = 149 := by omega
                    subst i
                    exact checked149
                · by_cases h151 : i < 151
                  · have pos : i = 150 := by omega
                    subst i
                    exact checked150
                  · have pos : i = 151 := by omega
                    subst i
                    exact checked151
              · by_cases h154 : i < 154
                · by_cases h153 : i < 153
                  · have pos : i = 152 := by omega
                    subst i
                    exact checked152
                  · have pos : i = 153 := by omega
                    subst i
                    exact checked153
                · by_cases h155 : i < 155
                  · have pos : i = 154 := by omega
                    subst i
                    exact checked154
                  · have pos : i = 155 := by omega
                    subst i
                    exact checked155
        · by_cases h172 : i < 172
          · by_cases h164 : i < 164
            · by_cases h160 : i < 160
              · by_cases h158 : i < 158
                · by_cases h157 : i < 157
                  · have pos : i = 156 := by omega
                    subst i
                    exact checked156
                  · have pos : i = 157 := by omega
                    subst i
                    exact checked157
                · by_cases h159 : i < 159
                  · have pos : i = 158 := by omega
                    subst i
                    exact checked158
                  · have pos : i = 159 := by omega
                    subst i
                    exact checked159
              · by_cases h162 : i < 162
                · by_cases h161 : i < 161
                  · have pos : i = 160 := by omega
                    subst i
                    exact checked160
                  · have pos : i = 161 := by omega
                    subst i
                    exact checked161
                · by_cases h163 : i < 163
                  · have pos : i = 162 := by omega
                    subst i
                    exact checked162
                  · have pos : i = 163 := by omega
                    subst i
                    exact checked163
            · by_cases h168 : i < 168
              · by_cases h166 : i < 166
                · by_cases h165 : i < 165
                  · have pos : i = 164 := by omega
                    subst i
                    exact checked164
                  · have pos : i = 165 := by omega
                    subst i
                    exact checked165
                · by_cases h167 : i < 167
                  · have pos : i = 166 := by omega
                    subst i
                    exact checked166
                  · have pos : i = 167 := by omega
                    subst i
                    exact checked167
              · by_cases h170 : i < 170
                · by_cases h169 : i < 169
                  · have pos : i = 168 := by omega
                    subst i
                    exact checked168
                  · have pos : i = 169 := by omega
                    subst i
                    exact checked169
                · by_cases h171 : i < 171
                  · have pos : i = 170 := by omega
                    subst i
                    exact checked170
                  · have pos : i = 171 := by omega
                    subst i
                    exact checked171
          · by_cases h180 : i < 180
            · by_cases h176 : i < 176
              · by_cases h174 : i < 174
                · by_cases h173 : i < 173
                  · have pos : i = 172 := by omega
                    subst i
                    exact checked172
                  · have pos : i = 173 := by omega
                    subst i
                    exact checked173
                · by_cases h175 : i < 175
                  · have pos : i = 174 := by omega
                    subst i
                    exact checked174
                  · have pos : i = 175 := by omega
                    subst i
                    exact checked175
              · by_cases h178 : i < 178
                · by_cases h177 : i < 177
                  · have pos : i = 176 := by omega
                    subst i
                    exact checked176
                  · have pos : i = 177 := by omega
                    subst i
                    exact checked177
                · by_cases h179 : i < 179
                  · have pos : i = 178 := by omega
                    subst i
                    exact checked178
                  · have pos : i = 179 := by omega
                    subst i
                    exact checked179
            · by_cases h184 : i < 184
              · by_cases h182 : i < 182
                · by_cases h181 : i < 181
                  · have pos : i = 180 := by omega
                    subst i
                    exact checked180
                  · have pos : i = 181 := by omega
                    subst i
                    exact checked181
                · by_cases h183 : i < 183
                  · have pos : i = 182 := by omega
                    subst i
                    exact checked182
                  · have pos : i = 183 := by omega
                    subst i
                    exact checked183
              · by_cases h186 : i < 186
                · by_cases h185 : i < 185
                  · have pos : i = 184 := by omega
                    subst i
                    exact checked184
                  · have pos : i = 185 := by omega
                    subst i
                    exact checked185
                · by_cases h187 : i < 187
                  · have pos : i = 186 := by omega
                    subst i
                    exact checked186
                  · have pos : i = 187 := by omega
                    subst i
                    exact checked187
      · by_cases h219 : i < 219
        · by_cases h203 : i < 203
          · by_cases h195 : i < 195
            · by_cases h191 : i < 191
              · by_cases h189 : i < 189
                · have pos : i = 188 := by omega
                  subst i
                  exact checked188
                · by_cases h190 : i < 190
                  · have pos : i = 189 := by omega
                    subst i
                    exact checked189
                  · have pos : i = 190 := by omega
                    subst i
                    exact checked190
              · by_cases h193 : i < 193
                · by_cases h192 : i < 192
                  · have pos : i = 191 := by omega
                    subst i
                    exact checked191
                  · have pos : i = 192 := by omega
                    subst i
                    exact checked192
                · by_cases h194 : i < 194
                  · have pos : i = 193 := by omega
                    subst i
                    exact checked193
                  · have pos : i = 194 := by omega
                    subst i
                    exact checked194
            · by_cases h199 : i < 199
              · by_cases h197 : i < 197
                · by_cases h196 : i < 196
                  · have pos : i = 195 := by omega
                    subst i
                    exact checked195
                  · have pos : i = 196 := by omega
                    subst i
                    exact checked196
                · by_cases h198 : i < 198
                  · have pos : i = 197 := by omega
                    subst i
                    exact checked197
                  · have pos : i = 198 := by omega
                    subst i
                    exact checked198
              · by_cases h201 : i < 201
                · by_cases h200 : i < 200
                  · have pos : i = 199 := by omega
                    subst i
                    exact checked199
                  · have pos : i = 200 := by omega
                    subst i
                    exact checked200
                · by_cases h202 : i < 202
                  · have pos : i = 201 := by omega
                    subst i
                    exact checked201
                  · have pos : i = 202 := by omega
                    subst i
                    exact checked202
          · by_cases h211 : i < 211
            · by_cases h207 : i < 207
              · by_cases h205 : i < 205
                · by_cases h204 : i < 204
                  · have pos : i = 203 := by omega
                    subst i
                    exact checked203
                  · have pos : i = 204 := by omega
                    subst i
                    exact checked204
                · by_cases h206 : i < 206
                  · have pos : i = 205 := by omega
                    subst i
                    exact checked205
                  · have pos : i = 206 := by omega
                    subst i
                    exact checked206
              · by_cases h209 : i < 209
                · by_cases h208 : i < 208
                  · have pos : i = 207 := by omega
                    subst i
                    exact checked207
                  · have pos : i = 208 := by omega
                    subst i
                    exact checked208
                · by_cases h210 : i < 210
                  · have pos : i = 209 := by omega
                    subst i
                    exact checked209
                  · have pos : i = 210 := by omega
                    subst i
                    exact checked210
            · by_cases h215 : i < 215
              · by_cases h213 : i < 213
                · by_cases h212 : i < 212
                  · have pos : i = 211 := by omega
                    subst i
                    exact checked211
                  · have pos : i = 212 := by omega
                    subst i
                    exact checked212
                · by_cases h214 : i < 214
                  · have pos : i = 213 := by omega
                    subst i
                    exact checked213
                  · have pos : i = 214 := by omega
                    subst i
                    exact checked214
              · by_cases h217 : i < 217
                · by_cases h216 : i < 216
                  · have pos : i = 215 := by omega
                    subst i
                    exact checked215
                  · have pos : i = 216 := by omega
                    subst i
                    exact checked216
                · by_cases h218 : i < 218
                  · have pos : i = 217 := by omega
                    subst i
                    exact checked217
                  · have pos : i = 218 := by omega
                    subst i
                    exact checked218
        · by_cases h235 : i < 235
          · by_cases h227 : i < 227
            · by_cases h223 : i < 223
              · by_cases h221 : i < 221
                · by_cases h220 : i < 220
                  · have pos : i = 219 := by omega
                    subst i
                    exact checked219
                  · have pos : i = 220 := by omega
                    subst i
                    exact checked220
                · by_cases h222 : i < 222
                  · have pos : i = 221 := by omega
                    subst i
                    exact checked221
                  · have pos : i = 222 := by omega
                    subst i
                    exact checked222
              · by_cases h225 : i < 225
                · by_cases h224 : i < 224
                  · have pos : i = 223 := by omega
                    subst i
                    exact checked223
                  · have pos : i = 224 := by omega
                    subst i
                    exact checked224
                · by_cases h226 : i < 226
                  · have pos : i = 225 := by omega
                    subst i
                    exact checked225
                  · have pos : i = 226 := by omega
                    subst i
                    exact checked226
            · by_cases h231 : i < 231
              · by_cases h229 : i < 229
                · by_cases h228 : i < 228
                  · have pos : i = 227 := by omega
                    subst i
                    exact checked227
                  · have pos : i = 228 := by omega
                    subst i
                    exact checked228
                · by_cases h230 : i < 230
                  · have pos : i = 229 := by omega
                    subst i
                    exact checked229
                  · have pos : i = 230 := by omega
                    subst i
                    exact checked230
              · by_cases h233 : i < 233
                · by_cases h232 : i < 232
                  · have pos : i = 231 := by omega
                    subst i
                    exact checked231
                  · have pos : i = 232 := by omega
                    subst i
                    exact checked232
                · by_cases h234 : i < 234
                  · have pos : i = 233 := by omega
                    subst i
                    exact checked233
                  · have pos : i = 234 := by omega
                    subst i
                    exact checked234
          · by_cases h243 : i < 243
            · by_cases h239 : i < 239
              · by_cases h237 : i < 237
                · by_cases h236 : i < 236
                  · have pos : i = 235 := by omega
                    subst i
                    exact checked235
                  · have pos : i = 236 := by omega
                    subst i
                    exact checked236
                · by_cases h238 : i < 238
                  · have pos : i = 237 := by omega
                    subst i
                    exact checked237
                  · have pos : i = 238 := by omega
                    subst i
                    exact checked238
              · by_cases h241 : i < 241
                · by_cases h240 : i < 240
                  · have pos : i = 239 := by omega
                    subst i
                    exact checked239
                  · have pos : i = 240 := by omega
                    subst i
                    exact checked240
                · by_cases h242 : i < 242
                  · have pos : i = 241 := by omega
                    subst i
                    exact checked241
                  · have pos : i = 242 := by omega
                    subst i
                    exact checked242
            · by_cases h247 : i < 247
              · by_cases h245 : i < 245
                · by_cases h244 : i < 244
                  · have pos : i = 243 := by omega
                    subst i
                    exact checked243
                  · have pos : i = 244 := by omega
                    subst i
                    exact checked244
                · by_cases h246 : i < 246
                  · have pos : i = 245 := by omega
                    subst i
                    exact checked245
                  · have pos : i = 246 := by omega
                    subst i
                    exact checked246
              · by_cases h249 : i < 249
                · by_cases h248 : i < 248
                  · have pos : i = 247 := by omega
                    subst i
                    exact checked247
                  · have pos : i = 248 := by omega
                    subst i
                    exact checked248
                · by_cases h250 : i < 250
                  · have pos : i = 249 := by omega
                    subst i
                    exact checked249
                  · have pos : i = 250 := by omega
                    subst i
                    exact checked250
  · by_cases h377 : i < 377
    · by_cases h314 : i < 314
      · by_cases h282 : i < 282
        · by_cases h266 : i < 266
          · by_cases h258 : i < 258
            · by_cases h254 : i < 254
              · by_cases h252 : i < 252
                · have pos : i = 251 := by omega
                  subst i
                  exact checked251
                · by_cases h253 : i < 253
                  · have pos : i = 252 := by omega
                    subst i
                    exact checked252
                  · have pos : i = 253 := by omega
                    subst i
                    exact checked253
              · by_cases h256 : i < 256
                · by_cases h255 : i < 255
                  · have pos : i = 254 := by omega
                    subst i
                    exact checked254
                  · have pos : i = 255 := by omega
                    subst i
                    exact checked255
                · by_cases h257 : i < 257
                  · have pos : i = 256 := by omega
                    subst i
                    exact checked256
                  · have pos : i = 257 := by omega
                    subst i
                    exact checked257
            · by_cases h262 : i < 262
              · by_cases h260 : i < 260
                · by_cases h259 : i < 259
                  · have pos : i = 258 := by omega
                    subst i
                    exact checked258
                  · have pos : i = 259 := by omega
                    subst i
                    exact checked259
                · by_cases h261 : i < 261
                  · have pos : i = 260 := by omega
                    subst i
                    exact checked260
                  · have pos : i = 261 := by omega
                    subst i
                    exact checked261
              · by_cases h264 : i < 264
                · by_cases h263 : i < 263
                  · have pos : i = 262 := by omega
                    subst i
                    exact checked262
                  · have pos : i = 263 := by omega
                    subst i
                    exact checked263
                · by_cases h265 : i < 265
                  · have pos : i = 264 := by omega
                    subst i
                    exact checked264
                  · have pos : i = 265 := by omega
                    subst i
                    exact checked265
          · by_cases h274 : i < 274
            · by_cases h270 : i < 270
              · by_cases h268 : i < 268
                · by_cases h267 : i < 267
                  · have pos : i = 266 := by omega
                    subst i
                    exact checked266
                  · have pos : i = 267 := by omega
                    subst i
                    exact checked267
                · by_cases h269 : i < 269
                  · have pos : i = 268 := by omega
                    subst i
                    exact checked268
                  · have pos : i = 269 := by omega
                    subst i
                    exact checked269
              · by_cases h272 : i < 272
                · by_cases h271 : i < 271
                  · have pos : i = 270 := by omega
                    subst i
                    exact checked270
                  · have pos : i = 271 := by omega
                    subst i
                    exact checked271
                · by_cases h273 : i < 273
                  · have pos : i = 272 := by omega
                    subst i
                    exact checked272
                  · have pos : i = 273 := by omega
                    subst i
                    exact checked273
            · by_cases h278 : i < 278
              · by_cases h276 : i < 276
                · by_cases h275 : i < 275
                  · have pos : i = 274 := by omega
                    subst i
                    exact checked274
                  · have pos : i = 275 := by omega
                    subst i
                    exact checked275
                · by_cases h277 : i < 277
                  · have pos : i = 276 := by omega
                    subst i
                    exact checked276
                  · have pos : i = 277 := by omega
                    subst i
                    exact checked277
              · by_cases h280 : i < 280
                · by_cases h279 : i < 279
                  · have pos : i = 278 := by omega
                    subst i
                    exact checked278
                  · have pos : i = 279 := by omega
                    subst i
                    exact checked279
                · by_cases h281 : i < 281
                  · have pos : i = 280 := by omega
                    subst i
                    exact checked280
                  · have pos : i = 281 := by omega
                    subst i
                    exact checked281
        · by_cases h298 : i < 298
          · by_cases h290 : i < 290
            · by_cases h286 : i < 286
              · by_cases h284 : i < 284
                · by_cases h283 : i < 283
                  · have pos : i = 282 := by omega
                    subst i
                    exact checked282
                  · have pos : i = 283 := by omega
                    subst i
                    exact checked283
                · by_cases h285 : i < 285
                  · have pos : i = 284 := by omega
                    subst i
                    exact checked284
                  · have pos : i = 285 := by omega
                    subst i
                    exact checked285
              · by_cases h288 : i < 288
                · by_cases h287 : i < 287
                  · have pos : i = 286 := by omega
                    subst i
                    exact checked286
                  · have pos : i = 287 := by omega
                    subst i
                    exact checked287
                · by_cases h289 : i < 289
                  · have pos : i = 288 := by omega
                    subst i
                    exact checked288
                  · have pos : i = 289 := by omega
                    subst i
                    exact checked289
            · by_cases h294 : i < 294
              · by_cases h292 : i < 292
                · by_cases h291 : i < 291
                  · have pos : i = 290 := by omega
                    subst i
                    exact checked290
                  · have pos : i = 291 := by omega
                    subst i
                    exact checked291
                · by_cases h293 : i < 293
                  · have pos : i = 292 := by omega
                    subst i
                    exact checked292
                  · have pos : i = 293 := by omega
                    subst i
                    exact checked293
              · by_cases h296 : i < 296
                · by_cases h295 : i < 295
                  · have pos : i = 294 := by omega
                    subst i
                    exact checked294
                  · have pos : i = 295 := by omega
                    subst i
                    exact checked295
                · by_cases h297 : i < 297
                  · have pos : i = 296 := by omega
                    subst i
                    exact checked296
                  · have pos : i = 297 := by omega
                    subst i
                    exact checked297
          · by_cases h306 : i < 306
            · by_cases h302 : i < 302
              · by_cases h300 : i < 300
                · by_cases h299 : i < 299
                  · have pos : i = 298 := by omega
                    subst i
                    exact checked298
                  · have pos : i = 299 := by omega
                    subst i
                    exact checked299
                · by_cases h301 : i < 301
                  · have pos : i = 300 := by omega
                    subst i
                    exact checked300
                  · have pos : i = 301 := by omega
                    subst i
                    exact checked301
              · by_cases h304 : i < 304
                · by_cases h303 : i < 303
                  · have pos : i = 302 := by omega
                    subst i
                    exact checked302
                  · have pos : i = 303 := by omega
                    subst i
                    exact checked303
                · by_cases h305 : i < 305
                  · have pos : i = 304 := by omega
                    subst i
                    exact checked304
                  · have pos : i = 305 := by omega
                    subst i
                    exact checked305
            · by_cases h310 : i < 310
              · by_cases h308 : i < 308
                · by_cases h307 : i < 307
                  · have pos : i = 306 := by omega
                    subst i
                    exact checked306
                  · have pos : i = 307 := by omega
                    subst i
                    exact checked307
                · by_cases h309 : i < 309
                  · have pos : i = 308 := by omega
                    subst i
                    exact checked308
                  · have pos : i = 309 := by omega
                    subst i
                    exact checked309
              · by_cases h312 : i < 312
                · by_cases h311 : i < 311
                  · have pos : i = 310 := by omega
                    subst i
                    exact checked310
                  · have pos : i = 311 := by omega
                    subst i
                    exact checked311
                · by_cases h313 : i < 313
                  · have pos : i = 312 := by omega
                    subst i
                    exact checked312
                  · have pos : i = 313 := by omega
                    subst i
                    exact checked313
      · by_cases h345 : i < 345
        · by_cases h329 : i < 329
          · by_cases h321 : i < 321
            · by_cases h317 : i < 317
              · by_cases h315 : i < 315
                · have pos : i = 314 := by omega
                  subst i
                  exact checked314
                · by_cases h316 : i < 316
                  · have pos : i = 315 := by omega
                    subst i
                    exact checked315
                  · have pos : i = 316 := by omega
                    subst i
                    exact checked316
              · by_cases h319 : i < 319
                · by_cases h318 : i < 318
                  · have pos : i = 317 := by omega
                    subst i
                    exact checked317
                  · have pos : i = 318 := by omega
                    subst i
                    exact checked318
                · by_cases h320 : i < 320
                  · have pos : i = 319 := by omega
                    subst i
                    exact checked319
                  · have pos : i = 320 := by omega
                    subst i
                    exact checked320
            · by_cases h325 : i < 325
              · by_cases h323 : i < 323
                · by_cases h322 : i < 322
                  · have pos : i = 321 := by omega
                    subst i
                    exact checked321
                  · have pos : i = 322 := by omega
                    subst i
                    exact checked322
                · by_cases h324 : i < 324
                  · have pos : i = 323 := by omega
                    subst i
                    exact checked323
                  · have pos : i = 324 := by omega
                    subst i
                    exact checked324
              · by_cases h327 : i < 327
                · by_cases h326 : i < 326
                  · have pos : i = 325 := by omega
                    subst i
                    exact checked325
                  · have pos : i = 326 := by omega
                    subst i
                    exact checked326
                · by_cases h328 : i < 328
                  · have pos : i = 327 := by omega
                    subst i
                    exact checked327
                  · have pos : i = 328 := by omega
                    subst i
                    exact checked328
          · by_cases h337 : i < 337
            · by_cases h333 : i < 333
              · by_cases h331 : i < 331
                · by_cases h330 : i < 330
                  · have pos : i = 329 := by omega
                    subst i
                    exact checked329
                  · have pos : i = 330 := by omega
                    subst i
                    exact checked330
                · by_cases h332 : i < 332
                  · have pos : i = 331 := by omega
                    subst i
                    exact checked331
                  · have pos : i = 332 := by omega
                    subst i
                    exact checked332
              · by_cases h335 : i < 335
                · by_cases h334 : i < 334
                  · have pos : i = 333 := by omega
                    subst i
                    exact checked333
                  · have pos : i = 334 := by omega
                    subst i
                    exact checked334
                · by_cases h336 : i < 336
                  · have pos : i = 335 := by omega
                    subst i
                    exact checked335
                  · have pos : i = 336 := by omega
                    subst i
                    exact checked336
            · by_cases h341 : i < 341
              · by_cases h339 : i < 339
                · by_cases h338 : i < 338
                  · have pos : i = 337 := by omega
                    subst i
                    exact checked337
                  · have pos : i = 338 := by omega
                    subst i
                    exact checked338
                · by_cases h340 : i < 340
                  · have pos : i = 339 := by omega
                    subst i
                    exact checked339
                  · have pos : i = 340 := by omega
                    subst i
                    exact checked340
              · by_cases h343 : i < 343
                · by_cases h342 : i < 342
                  · have pos : i = 341 := by omega
                    subst i
                    exact checked341
                  · have pos : i = 342 := by omega
                    subst i
                    exact checked342
                · by_cases h344 : i < 344
                  · have pos : i = 343 := by omega
                    subst i
                    exact checked343
                  · have pos : i = 344 := by omega
                    subst i
                    exact checked344
        · by_cases h361 : i < 361
          · by_cases h353 : i < 353
            · by_cases h349 : i < 349
              · by_cases h347 : i < 347
                · by_cases h346 : i < 346
                  · have pos : i = 345 := by omega
                    subst i
                    exact checked345
                  · have pos : i = 346 := by omega
                    subst i
                    exact checked346
                · by_cases h348 : i < 348
                  · have pos : i = 347 := by omega
                    subst i
                    exact checked347
                  · have pos : i = 348 := by omega
                    subst i
                    exact checked348
              · by_cases h351 : i < 351
                · by_cases h350 : i < 350
                  · have pos : i = 349 := by omega
                    subst i
                    exact checked349
                  · have pos : i = 350 := by omega
                    subst i
                    exact checked350
                · by_cases h352 : i < 352
                  · have pos : i = 351 := by omega
                    subst i
                    exact checked351
                  · have pos : i = 352 := by omega
                    subst i
                    exact checked352
            · by_cases h357 : i < 357
              · by_cases h355 : i < 355
                · by_cases h354 : i < 354
                  · have pos : i = 353 := by omega
                    subst i
                    exact checked353
                  · have pos : i = 354 := by omega
                    subst i
                    exact checked354
                · by_cases h356 : i < 356
                  · have pos : i = 355 := by omega
                    subst i
                    exact checked355
                  · have pos : i = 356 := by omega
                    subst i
                    exact checked356
              · by_cases h359 : i < 359
                · by_cases h358 : i < 358
                  · have pos : i = 357 := by omega
                    subst i
                    exact checked357
                  · have pos : i = 358 := by omega
                    subst i
                    exact checked358
                · by_cases h360 : i < 360
                  · have pos : i = 359 := by omega
                    subst i
                    exact checked359
                  · have pos : i = 360 := by omega
                    subst i
                    exact checked360
          · by_cases h369 : i < 369
            · by_cases h365 : i < 365
              · by_cases h363 : i < 363
                · by_cases h362 : i < 362
                  · have pos : i = 361 := by omega
                    subst i
                    exact checked361
                  · have pos : i = 362 := by omega
                    subst i
                    exact checked362
                · by_cases h364 : i < 364
                  · have pos : i = 363 := by omega
                    subst i
                    exact checked363
                  · have pos : i = 364 := by omega
                    subst i
                    exact checked364
              · by_cases h367 : i < 367
                · by_cases h366 : i < 366
                  · have pos : i = 365 := by omega
                    subst i
                    exact checked365
                  · have pos : i = 366 := by omega
                    subst i
                    exact checked366
                · by_cases h368 : i < 368
                  · have pos : i = 367 := by omega
                    subst i
                    exact checked367
                  · have pos : i = 368 := by omega
                    subst i
                    exact checked368
            · by_cases h373 : i < 373
              · by_cases h371 : i < 371
                · by_cases h370 : i < 370
                  · have pos : i = 369 := by omega
                    subst i
                    exact checked369
                  · have pos : i = 370 := by omega
                    subst i
                    exact checked370
                · by_cases h372 : i < 372
                  · have pos : i = 371 := by omega
                    subst i
                    exact checked371
                  · have pos : i = 372 := by omega
                    subst i
                    exact checked372
              · by_cases h375 : i < 375
                · by_cases h374 : i < 374
                  · have pos : i = 373 := by omega
                    subst i
                    exact checked373
                  · have pos : i = 374 := by omega
                    subst i
                    exact checked374
                · by_cases h376 : i < 376
                  · have pos : i = 375 := by omega
                    subst i
                    exact checked375
                  · have pos : i = 376 := by omega
                    subst i
                    exact checked376
    · by_cases h440 : i < 440
      · by_cases h408 : i < 408
        · by_cases h392 : i < 392
          · by_cases h384 : i < 384
            · by_cases h380 : i < 380
              · by_cases h378 : i < 378
                · have pos : i = 377 := by omega
                  subst i
                  exact checked377
                · by_cases h379 : i < 379
                  · have pos : i = 378 := by omega
                    subst i
                    exact checked378
                  · have pos : i = 379 := by omega
                    subst i
                    exact checked379
              · by_cases h382 : i < 382
                · by_cases h381 : i < 381
                  · have pos : i = 380 := by omega
                    subst i
                    exact checked380
                  · have pos : i = 381 := by omega
                    subst i
                    exact checked381
                · by_cases h383 : i < 383
                  · have pos : i = 382 := by omega
                    subst i
                    exact checked382
                  · have pos : i = 383 := by omega
                    subst i
                    exact checked383
            · by_cases h388 : i < 388
              · by_cases h386 : i < 386
                · by_cases h385 : i < 385
                  · have pos : i = 384 := by omega
                    subst i
                    exact checked384
                  · have pos : i = 385 := by omega
                    subst i
                    exact checked385
                · by_cases h387 : i < 387
                  · have pos : i = 386 := by omega
                    subst i
                    exact checked386
                  · have pos : i = 387 := by omega
                    subst i
                    exact checked387
              · by_cases h390 : i < 390
                · by_cases h389 : i < 389
                  · have pos : i = 388 := by omega
                    subst i
                    exact checked388
                  · have pos : i = 389 := by omega
                    subst i
                    exact checked389
                · by_cases h391 : i < 391
                  · have pos : i = 390 := by omega
                    subst i
                    exact checked390
                  · have pos : i = 391 := by omega
                    subst i
                    exact checked391
          · by_cases h400 : i < 400
            · by_cases h396 : i < 396
              · by_cases h394 : i < 394
                · by_cases h393 : i < 393
                  · have pos : i = 392 := by omega
                    subst i
                    exact checked392
                  · have pos : i = 393 := by omega
                    subst i
                    exact checked393
                · by_cases h395 : i < 395
                  · have pos : i = 394 := by omega
                    subst i
                    exact checked394
                  · have pos : i = 395 := by omega
                    subst i
                    exact checked395
              · by_cases h398 : i < 398
                · by_cases h397 : i < 397
                  · have pos : i = 396 := by omega
                    subst i
                    exact checked396
                  · have pos : i = 397 := by omega
                    subst i
                    exact checked397
                · by_cases h399 : i < 399
                  · have pos : i = 398 := by omega
                    subst i
                    exact checked398
                  · have pos : i = 399 := by omega
                    subst i
                    exact checked399
            · by_cases h404 : i < 404
              · by_cases h402 : i < 402
                · by_cases h401 : i < 401
                  · have pos : i = 400 := by omega
                    subst i
                    exact checked400
                  · have pos : i = 401 := by omega
                    subst i
                    exact checked401
                · by_cases h403 : i < 403
                  · have pos : i = 402 := by omega
                    subst i
                    exact checked402
                  · have pos : i = 403 := by omega
                    subst i
                    exact checked403
              · by_cases h406 : i < 406
                · by_cases h405 : i < 405
                  · have pos : i = 404 := by omega
                    subst i
                    exact checked404
                  · have pos : i = 405 := by omega
                    subst i
                    exact checked405
                · by_cases h407 : i < 407
                  · have pos : i = 406 := by omega
                    subst i
                    exact checked406
                  · have pos : i = 407 := by omega
                    subst i
                    exact checked407
        · by_cases h424 : i < 424
          · by_cases h416 : i < 416
            · by_cases h412 : i < 412
              · by_cases h410 : i < 410
                · by_cases h409 : i < 409
                  · have pos : i = 408 := by omega
                    subst i
                    exact checked408
                  · have pos : i = 409 := by omega
                    subst i
                    exact checked409
                · by_cases h411 : i < 411
                  · have pos : i = 410 := by omega
                    subst i
                    exact checked410
                  · have pos : i = 411 := by omega
                    subst i
                    exact checked411
              · by_cases h414 : i < 414
                · by_cases h413 : i < 413
                  · have pos : i = 412 := by omega
                    subst i
                    exact checked412
                  · have pos : i = 413 := by omega
                    subst i
                    exact checked413
                · by_cases h415 : i < 415
                  · have pos : i = 414 := by omega
                    subst i
                    exact checked414
                  · have pos : i = 415 := by omega
                    subst i
                    exact checked415
            · by_cases h420 : i < 420
              · by_cases h418 : i < 418
                · by_cases h417 : i < 417
                  · have pos : i = 416 := by omega
                    subst i
                    exact checked416
                  · have pos : i = 417 := by omega
                    subst i
                    exact checked417
                · by_cases h419 : i < 419
                  · have pos : i = 418 := by omega
                    subst i
                    exact checked418
                  · have pos : i = 419 := by omega
                    subst i
                    exact checked419
              · by_cases h422 : i < 422
                · by_cases h421 : i < 421
                  · have pos : i = 420 := by omega
                    subst i
                    exact checked420
                  · have pos : i = 421 := by omega
                    subst i
                    exact checked421
                · by_cases h423 : i < 423
                  · have pos : i = 422 := by omega
                    subst i
                    exact checked422
                  · have pos : i = 423 := by omega
                    subst i
                    exact checked423
          · by_cases h432 : i < 432
            · by_cases h428 : i < 428
              · by_cases h426 : i < 426
                · by_cases h425 : i < 425
                  · have pos : i = 424 := by omega
                    subst i
                    exact checked424
                  · have pos : i = 425 := by omega
                    subst i
                    exact checked425
                · by_cases h427 : i < 427
                  · have pos : i = 426 := by omega
                    subst i
                    exact checked426
                  · have pos : i = 427 := by omega
                    subst i
                    exact checked427
              · by_cases h430 : i < 430
                · by_cases h429 : i < 429
                  · have pos : i = 428 := by omega
                    subst i
                    exact checked428
                  · have pos : i = 429 := by omega
                    subst i
                    exact checked429
                · by_cases h431 : i < 431
                  · have pos : i = 430 := by omega
                    subst i
                    exact checked430
                  · have pos : i = 431 := by omega
                    subst i
                    exact checked431
            · by_cases h436 : i < 436
              · by_cases h434 : i < 434
                · by_cases h433 : i < 433
                  · have pos : i = 432 := by omega
                    subst i
                    exact checked432
                  · have pos : i = 433 := by omega
                    subst i
                    exact checked433
                · by_cases h435 : i < 435
                  · have pos : i = 434 := by omega
                    subst i
                    exact checked434
                  · have pos : i = 435 := by omega
                    subst i
                    exact checked435
              · by_cases h438 : i < 438
                · by_cases h437 : i < 437
                  · have pos : i = 436 := by omega
                    subst i
                    exact checked436
                  · have pos : i = 437 := by omega
                    subst i
                    exact checked437
                · by_cases h439 : i < 439
                  · have pos : i = 438 := by omega
                    subst i
                    exact checked438
                  · have pos : i = 439 := by omega
                    subst i
                    exact checked439
      · by_cases h471 : i < 471
        · by_cases h455 : i < 455
          · by_cases h447 : i < 447
            · by_cases h443 : i < 443
              · by_cases h441 : i < 441
                · have pos : i = 440 := by omega
                  subst i
                  exact checked440
                · by_cases h442 : i < 442
                  · have pos : i = 441 := by omega
                    subst i
                    exact checked441
                  · have pos : i = 442 := by omega
                    subst i
                    exact checked442
              · by_cases h445 : i < 445
                · by_cases h444 : i < 444
                  · have pos : i = 443 := by omega
                    subst i
                    exact checked443
                  · have pos : i = 444 := by omega
                    subst i
                    exact checked444
                · by_cases h446 : i < 446
                  · have pos : i = 445 := by omega
                    subst i
                    exact checked445
                  · have pos : i = 446 := by omega
                    subst i
                    exact checked446
            · by_cases h451 : i < 451
              · by_cases h449 : i < 449
                · by_cases h448 : i < 448
                  · have pos : i = 447 := by omega
                    subst i
                    exact checked447
                  · have pos : i = 448 := by omega
                    subst i
                    exact checked448
                · by_cases h450 : i < 450
                  · have pos : i = 449 := by omega
                    subst i
                    exact checked449
                  · have pos : i = 450 := by omega
                    subst i
                    exact checked450
              · by_cases h453 : i < 453
                · by_cases h452 : i < 452
                  · have pos : i = 451 := by omega
                    subst i
                    exact checked451
                  · have pos : i = 452 := by omega
                    subst i
                    exact checked452
                · by_cases h454 : i < 454
                  · have pos : i = 453 := by omega
                    subst i
                    exact checked453
                  · have pos : i = 454 := by omega
                    subst i
                    exact checked454
          · by_cases h463 : i < 463
            · by_cases h459 : i < 459
              · by_cases h457 : i < 457
                · by_cases h456 : i < 456
                  · have pos : i = 455 := by omega
                    subst i
                    exact checked455
                  · have pos : i = 456 := by omega
                    subst i
                    exact checked456
                · by_cases h458 : i < 458
                  · have pos : i = 457 := by omega
                    subst i
                    exact checked457
                  · have pos : i = 458 := by omega
                    subst i
                    exact checked458
              · by_cases h461 : i < 461
                · by_cases h460 : i < 460
                  · have pos : i = 459 := by omega
                    subst i
                    exact checked459
                  · have pos : i = 460 := by omega
                    subst i
                    exact checked460
                · by_cases h462 : i < 462
                  · have pos : i = 461 := by omega
                    subst i
                    exact checked461
                  · have pos : i = 462 := by omega
                    subst i
                    exact checked462
            · by_cases h467 : i < 467
              · by_cases h465 : i < 465
                · by_cases h464 : i < 464
                  · have pos : i = 463 := by omega
                    subst i
                    exact checked463
                  · have pos : i = 464 := by omega
                    subst i
                    exact checked464
                · by_cases h466 : i < 466
                  · have pos : i = 465 := by omega
                    subst i
                    exact checked465
                  · have pos : i = 466 := by omega
                    subst i
                    exact checked466
              · by_cases h469 : i < 469
                · by_cases h468 : i < 468
                  · have pos : i = 467 := by omega
                    subst i
                    exact checked467
                  · have pos : i = 468 := by omega
                    subst i
                    exact checked468
                · by_cases h470 : i < 470
                  · have pos : i = 469 := by omega
                    subst i
                    exact checked469
                  · have pos : i = 470 := by omega
                    subst i
                    exact checked470
        · by_cases h487 : i < 487
          · by_cases h479 : i < 479
            · by_cases h475 : i < 475
              · by_cases h473 : i < 473
                · by_cases h472 : i < 472
                  · have pos : i = 471 := by omega
                    subst i
                    exact checked471
                  · have pos : i = 472 := by omega
                    subst i
                    exact checked472
                · by_cases h474 : i < 474
                  · have pos : i = 473 := by omega
                    subst i
                    exact checked473
                  · have pos : i = 474 := by omega
                    subst i
                    exact checked474
              · by_cases h477 : i < 477
                · by_cases h476 : i < 476
                  · have pos : i = 475 := by omega
                    subst i
                    exact checked475
                  · have pos : i = 476 := by omega
                    subst i
                    exact checked476
                · by_cases h478 : i < 478
                  · have pos : i = 477 := by omega
                    subst i
                    exact checked477
                  · have pos : i = 478 := by omega
                    subst i
                    exact checked478
            · by_cases h483 : i < 483
              · by_cases h481 : i < 481
                · by_cases h480 : i < 480
                  · have pos : i = 479 := by omega
                    subst i
                    exact checked479
                  · have pos : i = 480 := by omega
                    subst i
                    exact checked480
                · by_cases h482 : i < 482
                  · have pos : i = 481 := by omega
                    subst i
                    exact checked481
                  · have pos : i = 482 := by omega
                    subst i
                    exact checked482
              · by_cases h485 : i < 485
                · by_cases h484 : i < 484
                  · have pos : i = 483 := by omega
                    subst i
                    exact checked483
                  · have pos : i = 484 := by omega
                    subst i
                    exact checked484
                · by_cases h486 : i < 486
                  · have pos : i = 485 := by omega
                    subst i
                    exact checked485
                  · have pos : i = 486 := by omega
                    subst i
                    exact checked486
          · by_cases h495 : i < 495
            · by_cases h491 : i < 491
              · by_cases h489 : i < 489
                · by_cases h488 : i < 488
                  · have pos : i = 487 := by omega
                    subst i
                    exact checked487
                  · have pos : i = 488 := by omega
                    subst i
                    exact checked488
                · by_cases h490 : i < 490
                  · have pos : i = 489 := by omega
                    subst i
                    exact checked489
                  · have pos : i = 490 := by omega
                    subst i
                    exact checked490
              · by_cases h493 : i < 493
                · by_cases h492 : i < 492
                  · have pos : i = 491 := by omega
                    subst i
                    exact checked491
                  · have pos : i = 492 := by omega
                    subst i
                    exact checked492
                · by_cases h494 : i < 494
                  · have pos : i = 493 := by omega
                    subst i
                    exact checked493
                  · have pos : i = 494 := by omega
                    subst i
                    exact checked494
            · by_cases h499 : i < 499
              · by_cases h497 : i < 497
                · by_cases h496 : i < 496
                  · have pos : i = 495 := by omega
                    subst i
                    exact checked495
                  · have pos : i = 496 := by omega
                    subst i
                    exact checked496
                · by_cases h498 : i < 498
                  · have pos : i = 497 := by omega
                    subst i
                    exact checked497
                  · have pos : i = 498 := by omega
                    subst i
                    exact checked498
              · by_cases h501 : i < 501
                · by_cases h500 : i < 500
                  · have pos : i = 499 := by omega
                    subst i
                    exact checked499
                  · have pos : i = 500 := by omega
                    subst i
                    exact checked500
                · by_cases h502 : i < 502
                  · have pos : i = 501 := by omega
                    subst i
                    exact checked501
                  · have pos : i = 502 := by omega
                    subst i
                    exact checked502

/-- Every saturated triangle-free 25-vertex cut obstruction with at most 91 edges
with maximum degree at most nine has no vertex of degree four. -/
theorem noObstruction {A : AdjMatrix 25} (v : Fin 25) (bad : CutObstruction 25 0 91 A)
    (pivot : degree A v = 4) (cap : ∀ x, degree A x ≤ 9)
    (saturated : ∀ x y, x ≠ y → A x y = false → ∃ z, A x z = true ∧ A y z = true) : False := by
  apply impossible_of_scores (v := v) ⟨bad, pivot, cap, saturated⟩ rows
  intro word hw allowed
  obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.1 hw)
  have hcount : j < degreeFourStars9.count := by simpa only [GraphWordTable.size_maskArray] using hj
  rw [GraphWordTable.word_eq_getElem _ j hj] at allowed ⊢
  obtain ⟨i, hi, equal⟩ := index_selected hcount allowed
  rw [← equal]
  exact selected_scores i hi

#print axioms noObstruction

end DegreeFourStarNinetyOne
