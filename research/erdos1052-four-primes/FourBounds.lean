import Table11Part0
import Table11Part1
import Table11Part2
import Table11Part3
import Table17Part0
import Table17Part1
import Table17Part2
import Table17Part3
import Table23Part0
import Table23Part1
import Table23Part2
import Table23Part3
import Table31Part0
import Table31Part1
import Table31Part2
import Table31Part3

namespace Baseball6438.FourPrimes
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem cap_11 : fullBound 11 < 1875270/1000000 := by
  change ([row 11 0,row 11 1,row 11 2,row 11 3,row 11 4,row 11 5,row 11 6,row 11 7,row 11 8,row 11 9,row 11 10,row 11 11,row 11 12,row 11 13,row 11 14,row 11 15] : List ℚ).prod / (1-(6/(2:ℚ)^16+2/(3:ℚ)^10)) < _
  rw [row_11_0,row_11_1,row_11_2,row_11_3,row_11_4,row_11_5,row_11_6,row_11_7,row_11_8,row_11_9,row_11_10,row_11_11,row_11_12,row_11_13,row_11_14,row_11_15]
  decide +kernel

theorem cap_17 : fullBound 17 < 1951547/1000000 := by
  change ([row 17 0,row 17 1,row 17 2,row 17 3,row 17 4,row 17 5,row 17 6,row 17 7,row 17 8,row 17 9,row 17 10,row 17 11,row 17 12,row 17 13,row 17 14,row 17 15] : List ℚ).prod / (1-(6/(2:ℚ)^16+2/(3:ℚ)^10)) < _
  rw [row_17_0,row_17_1,row_17_2,row_17_3,row_17_4,row_17_5,row_17_6,row_17_7,row_17_8,row_17_9,row_17_10,row_17_11,row_17_12,row_17_13,row_17_14,row_17_15]
  decide +kernel

theorem cap_23 : fullBound 23 < 1993366/1000000 := by
  change ([row 23 0,row 23 1,row 23 2,row 23 3,row 23 4,row 23 5,row 23 6,row 23 7,row 23 8,row 23 9,row 23 10,row 23 11,row 23 12,row 23 13,row 23 14,row 23 15] : List ℚ).prod / (1-(6/(2:ℚ)^16+2/(3:ℚ)^10)) < _
  rw [row_23_0,row_23_1,row_23_2,row_23_3,row_23_4,row_23_5,row_23_6,row_23_7,row_23_8,row_23_9,row_23_10,row_23_11,row_23_12,row_23_13,row_23_14,row_23_15]
  decide +kernel

theorem cap_31 : fullBound 31 < 1999527/1000000 := by
  change ([row 31 0,row 31 1,row 31 2,row 31 3,row 31 4,row 31 5,row 31 6,row 31 7,row 31 8,row 31 9,row 31 10,row 31 11,row 31 12,row 31 13,row 31 14,row 31 15] : List ℚ).prod / (1-(6/(2:ℚ)^16+2/(3:ℚ)^10)) < _
  rw [row_31_0,row_31_1,row_31_2,row_31_3,row_31_4,row_31_5,row_31_6,row_31_7,row_31_8,row_31_9,row_31_10,row_31_11,row_31_12,row_31_13,row_31_14,row_31_15]
  decide +kernel

theorem deficit : (1999527/1000000:ℚ)*(1+1/2^14)*(1+1/3^12) < 2 := by decide +kernel

#print axioms cap_11
#print axioms cap_17
#print axioms cap_23
#print axioms cap_31
#print axioms deficit
end Baseball6438.FourPrimes
