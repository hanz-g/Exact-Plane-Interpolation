import EPI.UpperIntervals
import EPI.FiveData.Above.Top2507
import EPI.FiveData.Above.Top2544
import EPI.FiveData.Above.Top2735
import EPI.FiveData.Above.Top2772
import EPI.FiveData.Above.Top2963
import EPI.FiveData.Above.Top3000
import EPI.FiveData.Above.Top3037
import EPI.FiveData.Above.Top3191
import EPI.FiveData.Above.Top3228
import EPI.FiveData.Above.Top3265
import EPI.FiveData.Above.Top3419
import EPI.FiveData.Above.Top3456
import EPI.FiveData.Above.Top3493
import EPI.FiveData.Above.Top3647
import EPI.FiveData.Above.Top3684
import EPI.FiveData.Above.Top3721
import EPI.FiveData.Above.Top3875
import EPI.FiveData.Above.Top3912
import EPI.FiveData.Above.Top3949
import EPI.FiveData.Above.Top4103
import EPI.FiveData.Above.Top4140
import EPI.FiveData.Above.Top4177
import EPI.FiveData.Above.Top4331
import EPI.FiveData.Above.Top4368
import EPI.FiveData.Above.Top4405
import EPI.FiveData.Above.Top4442
import EPI.Top2500

namespace EPI.Roster.Upper
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem from2501to2800 : Interval 2501 2801 :=
  covered 2501 2801 (Checked.append (Checked.append Top2507.verified Top2544.verified) (Checked.append Top2735.verified Top2772.verified))
    (by decide +kernel)

theorem from2801to3100 : Interval 2801 3101 :=
  covered 2801 3101 (Checked.append Top2963.verified (Checked.append Top3000.verified Top3037.verified))
    (by decide +kernel)

theorem from3101to3400 : Interval 3101 3401 :=
  covered 3101 3401 (Checked.append Top3191.verified (Checked.append Top3228.verified Top3265.verified))
    (by decide +kernel)

theorem from3401to3700 : Interval 3401 3701 :=
  covered 3401 3701 (Checked.append (Checked.append Top3419.verified Top3456.verified) (Checked.append Top3493.verified (Checked.append Top3647.verified Top3684.verified)))
    (by decide +kernel)

theorem from3701to4000 : Interval 3701 4001 :=
  covered 3701 4001 (Checked.append (Checked.append Top3721.verified Top3875.verified) (Checked.append Top3912.verified Top3949.verified))
    (by decide +kernel)

theorem from4001to4300 : Interval 4001 4301 :=
  covered 4001 4301 (Checked.append Top4103.verified (Checked.append Top4140.verified Top4177.verified))
    (by decide +kernel)

theorem from4301to4500 : Interval 4301 4501 :=
  covered 4301 4501 (Checked.append (Checked.append Top4331.verified Top4368.verified) (Checked.append Top4405.verified Top4442.verified))
    (by decide +kernel)

theorem through4500 : Interval 0 4501 :=
  (Interval.join (Interval.join (Interval.join through2500 from2501to2800) (Interval.join from2801to3100 from3101to3400)) (Interval.join (Interval.join from3401to3700 from3701to4000) (Interval.join from4001to4300 from4301to4500)))

end EPI.Roster.Upper
