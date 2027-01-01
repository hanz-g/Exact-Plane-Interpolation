import EPI.UpperIntervals
import EPI.FiveData.Above.Top6303
import EPI.FiveData.Above.Top6383
import EPI.FiveData.Above.Top6420
import EPI.FiveData.Above.Top6457
import EPI.FiveData.Above.Top6494
import EPI.FiveData.Above.Top6531
import EPI.FiveData.Above.Top6611
import EPI.FiveData.Above.Top6648
import EPI.FiveData.Above.Top6685
import EPI.FiveData.Above.Top6722
import EPI.FiveData.Above.Top6759
import EPI.FiveData.Above.Top6839
import EPI.FiveData.Above.Top6876
import EPI.Top6297

namespace EPI.Roster.Upper
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem from6298to6597 : Interval 6298 6598 :=
  covered 6298 6598 (Checked.append (Checked.append Top6303.verified (Checked.append Top6383.verified Top6420.verified)) (Checked.append Top6457.verified (Checked.append Top6494.verified Top6531.verified)))
    (by decide +kernel)

theorem from6598to6897 : Interval 6598 6898 :=
  covered 6598 6898 (Checked.append (Checked.append Top6611.verified (Checked.append Top6648.verified Top6685.verified)) (Checked.append (Checked.append Top6722.verified Top6759.verified) (Checked.append Top6839.verified Top6876.verified)))
    (by decide +kernel)

theorem from6898to6907 : Interval 6898 6908 :=
  covered 6898 6908 Checked.nil
    (by decide +kernel)

theorem through6907 : Interval 0 6908 :=
  (Interval.join (Interval.join through6297 from6298to6597) (Interval.join from6598to6897 from6898to6907))

end EPI.Roster.Upper
