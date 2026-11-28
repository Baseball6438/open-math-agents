import WheelPart0000
import WheelPart0025
import WheelPart0050
import WheelPart0075
import WheelPart0100
import WheelPart0125
import WheelPart0150
import WheelPart0175
import WheelPart0200
import WheelPart0225
import WheelPart0250
import WheelPart0275
import WheelPart0300
import WheelPart0325
import WheelPart0350
import WheelPart0375
import WheelPart0400
import WheelPart0425
import WheelPart0450
import WheelPart0475
import WheelPart0500
import WheelPart0525
import WheelPart0550
import WheelPart0575
import WheelPart0600
import WheelPart0625
import WheelPart0650
import WheelPart0675
import WheelPart0700
import WheelPart0725
import WheelPart0750
import WheelPart0775
import WheelPart0800
import WheelPart0825
import WheelPart0850
import WheelPart0875
import WheelPart0900
import WheelPart0925
import WheelPart0950
import WheelPart0975
import WheelPart1000


namespace Baseball6438.Erdos1052.Wheel
open Baseball6438.Pell
set_option maxRecDepth 100000
set_option maxHeartbeats 0


private theorem initial_stage : stage 0 = (39283243401137948412580149855724444097369119717615188657716220283172977163208439599690832514781868166051244022490179386776632896758524184864275146426772448731291252507636617225842363809116746293292828990836455811916929035216305181276775101400943228188721660698297398309288782522300855941556977754908476720078916564879892815634711028271618173916788757738209542253,343782215721099716471933511366613854071540289278641868442938163164947330065594829681582265080621526337472111200807226091220135917196675109739239717100466993779382134070007754624884070943685638378757055895283417624720428756923404210211103016056181375892396691588612161197997355125266627671368251336865601651039329507146161426877734750249206505417565185188018363996) := by decide +kernel
theorem wheel_gcd : Nat.gcd cofactor ((stage 1001).1+cofactor-1) = 1 := by
  have s0 := initial_stage
  have s25 := window_0 s0
  have s50 := window_25 s25
  have s75 := window_50 s50
  have s100 := window_75 s75
  have s125 := window_100 s100
  have s150 := window_125 s125
  have s175 := window_150 s150
  have s200 := window_175 s175
  have s225 := window_200 s200
  have s250 := window_225 s225
  have s275 := window_250 s250
  have s300 := window_275 s275
  have s325 := window_300 s300
  have s350 := window_325 s325
  have s375 := window_350 s350
  have s400 := window_375 s375
  have s425 := window_400 s400
  have s450 := window_425 s425
  have s475 := window_450 s450
  have s500 := window_475 s475
  have s525 := window_500 s500
  have s550 := window_525 s525
  have s575 := window_550 s550
  have s600 := window_575 s575
  have s625 := window_600 s600
  have s650 := window_625 s625
  have s675 := window_650 s650
  have s700 := window_675 s675
  have s725 := window_700 s700
  have s750 := window_725 s725
  have s775 := window_750 s750
  have s800 := window_775 s775
  have s825 := window_800 s800
  have s850 := window_825 s825
  have s875 := window_850 s850
  have s900 := window_875 s875
  have s925 := window_900 s900
  have s950 := window_925 s925
  have s975 := window_950 s950
  have s1000 := window_975 s975
  have s1001 := window_1000 s1000
  rw [s1001]
  decide +kernel
end Baseball6438.Erdos1052.Wheel
