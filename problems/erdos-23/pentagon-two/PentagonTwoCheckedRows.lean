import PentagonTwoCoverage
import PentagonTwoBox0E0
import PentagonTwoBox1E0
import PentagonTwoBox2E0
import PentagonTwoBox3E0
import PentagonTwoBox4E0
import PentagonTwoBox5E0
import PentagonTwoBox6E0
import PentagonTwoBox7E0
import PentagonTwoBox8E0
import PentagonTwoBox9E0
import PentagonTwoBox10E0
import PentagonTwoBox11E0
import PentagonTwoBox12E0
import PentagonTwoBox13E0
import PentagonTwoBox14E0
import PentagonTwoBox15E0
import PentagonTwoBox16E0
import PentagonTwoBox17E0
import PentagonTwoBox18E0
import PentagonTwoBox19E0
import PentagonTwoBox20E0
import PentagonTwoBox21E0
import PentagonTwoBox22E0
import PentagonTwoBox23E0
import PentagonTwoBox24E0
import PentagonTwoBox25E0
import PentagonTwoBox26E0
import PentagonTwoBox27E0
import PentagonTwoBox28E0
import PentagonTwoBox29E0
import PentagonTwoBox30E0
import PentagonTwoBox31E0
import PentagonTwoBox32E0
import PentagonTwoBox33E0
import PentagonTwoBox34E0
import PentagonTwoBox35E0
import PentagonTwoBox36E0
import PentagonTwoBox37E0
import PentagonTwoBox38E0
import PentagonTwoBox39E0
import PentagonTwoBox40E0
import PentagonTwoBox41E0
import PentagonTwoBox0E1
import PentagonTwoBox1E1
import PentagonTwoBox2E1
import PentagonTwoBox3E1
import PentagonTwoBox4E1
import PentagonTwoBox5E1
import PentagonTwoBox6E1
import PentagonTwoBox7E1
import PentagonTwoBox8E1
import PentagonTwoBox9E1
import PentagonTwoBox10E1
import PentagonTwoBox11E1
import PentagonTwoBox12E1
import PentagonTwoBox13E1
import PentagonTwoBox14E1
import PentagonTwoBox15E1
import PentagonTwoBox16E1
import PentagonTwoBox17E1
import PentagonTwoBox18E1
import PentagonTwoBox19E1
import PentagonTwoBox20E1
import PentagonTwoBox21E1
import PentagonTwoBox22E1
import PentagonTwoBox23E1
import PentagonTwoBox24E1
import PentagonTwoBox25E1
import PentagonTwoBox26E1
import PentagonTwoBox27E1
import PentagonTwoBox28E1
import PentagonTwoBox29E1
import PentagonTwoBox30E1
import PentagonTwoBox31E1
import PentagonTwoBox32E1
import PentagonTwoBox33E1
import PentagonTwoBox34E1
import PentagonTwoBox35E1
import PentagonTwoBox36E1
import PentagonTwoBox37E1
import PentagonTwoBox38E1
import PentagonTwoBox39E1
import PentagonTwoBox40E1
import PentagonTwoBox41E1

namespace Erdos23PentagonTwo

open Finset

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem doneRow {a : Row} (ha : a ∈ rows) {e : ℕ} (he : e ≤ 1) :
    ∃ c : BoxCertificate, c.checkRow a e = true := by
  interval_cases e <;> simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at ha
  · rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨pentagonTwoCert0_0, checkedBox0_0⟩
    · exact ⟨pentagonTwoCert1_0, checkedBox1_0⟩
    · exact ⟨pentagonTwoCert2_0, checkedBox2_0⟩
    · exact ⟨pentagonTwoCert3_0, checkedBox3_0⟩
    · exact ⟨pentagonTwoCert4_0, checkedBox4_0⟩
    · exact ⟨pentagonTwoCert5_0, checkedBox5_0⟩
    · exact ⟨pentagonTwoCert6_0, checkedBox6_0⟩
    · exact ⟨pentagonTwoCert7_0, checkedBox7_0⟩
    · exact ⟨pentagonTwoCert8_0, checkedBox8_0⟩
    · exact ⟨pentagonTwoCert9_0, checkedBox9_0⟩
    · exact ⟨pentagonTwoCert10_0, checkedBox10_0⟩
    · exact ⟨pentagonTwoCert11_0, checkedBox11_0⟩
    · exact ⟨pentagonTwoCert12_0, checkedBox12_0⟩
    · exact ⟨pentagonTwoCert13_0, checkedBox13_0⟩
    · exact ⟨pentagonTwoCert14_0, checkedBox14_0⟩
    · exact ⟨pentagonTwoCert15_0, checkedBox15_0⟩
    · exact ⟨pentagonTwoCert16_0, checkedBox16_0⟩
    · exact ⟨pentagonTwoCert17_0, checkedBox17_0⟩
    · exact ⟨pentagonTwoCert18_0, checkedBox18_0⟩
    · exact ⟨pentagonTwoCert19_0, checkedBox19_0⟩
    · exact ⟨pentagonTwoCert20_0, checkedBox20_0⟩
    · exact ⟨pentagonTwoCert21_0, checkedBox21_0⟩
    · exact ⟨pentagonTwoCert22_0, checkedBox22_0⟩
    · exact ⟨pentagonTwoCert23_0, checkedBox23_0⟩
    · exact ⟨pentagonTwoCert24_0, checkedBox24_0⟩
    · exact ⟨pentagonTwoCert25_0, checkedBox25_0⟩
    · exact ⟨pentagonTwoCert26_0, checkedBox26_0⟩
    · exact ⟨pentagonTwoCert27_0, checkedBox27_0⟩
    · exact ⟨pentagonTwoCert28_0, checkedBox28_0⟩
    · exact ⟨pentagonTwoCert29_0, checkedBox29_0⟩
    · exact ⟨pentagonTwoCert30_0, checkedBox30_0⟩
    · exact ⟨pentagonTwoCert31_0, checkedBox31_0⟩
    · exact ⟨pentagonTwoCert32_0, checkedBox32_0⟩
    · exact ⟨pentagonTwoCert33_0, checkedBox33_0⟩
    · exact ⟨pentagonTwoCert34_0, checkedBox34_0⟩
    · exact ⟨pentagonTwoCert35_0, checkedBox35_0⟩
    · exact ⟨pentagonTwoCert36_0, checkedBox36_0⟩
    · exact ⟨pentagonTwoCert37_0, checkedBox37_0⟩
    · exact ⟨pentagonTwoCert38_0, checkedBox38_0⟩
    · exact ⟨pentagonTwoCert39_0, checkedBox39_0⟩
    · exact ⟨pentagonTwoCert40_0, checkedBox40_0⟩
    · exact ⟨pentagonTwoCert41_0, checkedBox41_0⟩
  · rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨pentagonTwoCert0_1, checkedBox0_1⟩
    · exact ⟨pentagonTwoCert1_1, checkedBox1_1⟩
    · exact ⟨pentagonTwoCert2_1, checkedBox2_1⟩
    · exact ⟨pentagonTwoCert3_1, checkedBox3_1⟩
    · exact ⟨pentagonTwoCert4_1, checkedBox4_1⟩
    · exact ⟨pentagonTwoCert5_1, checkedBox5_1⟩
    · exact ⟨pentagonTwoCert6_1, checkedBox6_1⟩
    · exact ⟨pentagonTwoCert7_1, checkedBox7_1⟩
    · exact ⟨pentagonTwoCert8_1, checkedBox8_1⟩
    · exact ⟨pentagonTwoCert9_1, checkedBox9_1⟩
    · exact ⟨pentagonTwoCert10_1, checkedBox10_1⟩
    · exact ⟨pentagonTwoCert11_1, checkedBox11_1⟩
    · exact ⟨pentagonTwoCert12_1, checkedBox12_1⟩
    · exact ⟨pentagonTwoCert13_1, checkedBox13_1⟩
    · exact ⟨pentagonTwoCert14_1, checkedBox14_1⟩
    · exact ⟨pentagonTwoCert15_1, checkedBox15_1⟩
    · exact ⟨pentagonTwoCert16_1, checkedBox16_1⟩
    · exact ⟨pentagonTwoCert17_1, checkedBox17_1⟩
    · exact ⟨pentagonTwoCert18_1, checkedBox18_1⟩
    · exact ⟨pentagonTwoCert19_1, checkedBox19_1⟩
    · exact ⟨pentagonTwoCert20_1, checkedBox20_1⟩
    · exact ⟨pentagonTwoCert21_1, checkedBox21_1⟩
    · exact ⟨pentagonTwoCert22_1, checkedBox22_1⟩
    · exact ⟨pentagonTwoCert23_1, checkedBox23_1⟩
    · exact ⟨pentagonTwoCert24_1, checkedBox24_1⟩
    · exact ⟨pentagonTwoCert25_1, checkedBox25_1⟩
    · exact ⟨pentagonTwoCert26_1, checkedBox26_1⟩
    · exact ⟨pentagonTwoCert27_1, checkedBox27_1⟩
    · exact ⟨pentagonTwoCert28_1, checkedBox28_1⟩
    · exact ⟨pentagonTwoCert29_1, checkedBox29_1⟩
    · exact ⟨pentagonTwoCert30_1, checkedBox30_1⟩
    · exact ⟨pentagonTwoCert31_1, checkedBox31_1⟩
    · exact ⟨pentagonTwoCert32_1, checkedBox32_1⟩
    · exact ⟨pentagonTwoCert33_1, checkedBox33_1⟩
    · exact ⟨pentagonTwoCert34_1, checkedBox34_1⟩
    · exact ⟨pentagonTwoCert35_1, checkedBox35_1⟩
    · exact ⟨pentagonTwoCert36_1, checkedBox36_1⟩
    · exact ⟨pentagonTwoCert37_1, checkedBox37_1⟩
    · exact ⟨pentagonTwoCert38_1, checkedBox38_1⟩
    · exact ⟨pentagonTwoCert39_1, checkedBox39_1⟩
    · exact ⟨pentagonTwoCert40_1, checkedBox40_1⟩
    · exact ⟨pentagonTwoCert41_1, checkedBox41_1⟩

theorem arithmetic : Arithmetic := arithmeticOfRows doneRow

end Erdos23PentagonTwo

