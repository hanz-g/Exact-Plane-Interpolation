import EPI.UpperIntervals
import EPI.FiveData.Above.Top4559
import EPI.FiveData.Above.Top4596
import EPI.FiveData.Above.Top4633
import EPI.FiveData.Above.Top4670
import EPI.FiveData.Above.Top4787
import EPI.FiveData.Above.Top4824
import EPI.FiveData.Above.Top4861
import EPI.FiveData.Above.Top4898
import EPI.FiveData.Above.Top5015
import EPI.FiveData.Above.Top5052
import EPI.FiveData.Above.Top5089
import EPI.FiveData.Above.Top5126
import EPI.FiveData.Above.Top5243
import EPI.FiveData.Above.Top5280
import EPI.FiveData.Above.Top5317
import EPI.FiveData.Above.Top5354
import EPI.FiveData.Above.Top5471
import EPI.FiveData.Above.Top5508
import EPI.FiveData.Above.Top5545
import EPI.FiveData.Above.Top5582
import EPI.FiveData.Above.Top5699
import EPI.FiveData.Above.Top5736
import EPI.FiveData.Above.Top5773
import EPI.Top4500

namespace EPI.Roster.Upper
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem from4501to4800 : Interval 4501 4801 :=
  covered 4501 4801 (Checked.append (Checked.append Top4559.verified Top4596.verified) (Checked.append Top4633.verified (Checked.append Top4670.verified Top4787.verified)))
    (by decide +kernel)

theorem from4801to5100 : Interval 4801 5101 :=
  covered 4801 5101 (Checked.append (Checked.append Top4824.verified (Checked.append Top4861.verified Top4898.verified)) (Checked.append Top5015.verified (Checked.append Top5052.verified Top5089.verified)))
    (by decide +kernel)

theorem from5101to5400 : Interval 5101 5401 :=
  covered 5101 5401 (Checked.append (Checked.append Top5126.verified Top5243.verified) (Checked.append Top5280.verified (Checked.append Top5317.verified Top5354.verified)))
    (by decide +kernel)

theorem from5401to5700 : Interval 5401 5701 :=
  covered 5401 5701 (Checked.append (Checked.append Top5471.verified Top5508.verified) (Checked.append Top5545.verified (Checked.append Top5582.verified Top5699.verified)))
    (by decide +kernel)

theorem from5701to5798 : Interval 5701 5799 :=
  covered 5701 5799 (Checked.append Top5736.verified Top5773.verified)
    (by decide +kernel)

theorem through5798 : Interval 0 5799 :=
  (Interval.join (Interval.join through4500 (Interval.join from4501to4800 from4801to5100)) (Interval.join from5101to5400 (Interval.join from5401to5700 from5701to5798)))

end EPI.Roster.Upper
