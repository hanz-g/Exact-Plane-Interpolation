import EPI.UpperIntervals
import EPI.FiveData.Above.Top6913
import EPI.FiveData.Above.Top6950
import EPI.FiveData.Above.Top6987
import EPI.FiveData.Above.Top7067
import EPI.FiveData.Above.Top7104
import EPI.FiveData.Above.Top7141
import EPI.FiveData.Above.Top7178
import EPI.FiveData.Above.Top7215
import EPI.FiveData.Above.Top7252
import EPI.FiveData.Above.Top7295
import EPI.FiveData.Above.Top7332
import EPI.FiveData.Above.Top7369
import EPI.FiveData.Above.Top7406
import EPI.FiveData.Above.Top7443
import EPI.FiveData.Above.Top7480
import EPI.Top6907

namespace EPI.Roster.Upper
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem from6908to7207 : Interval 6908 7208 :=
  covered 6908 7208 (Checked.append (Checked.append Top6913.verified (Checked.append Top6950.verified Top6987.verified)) (Checked.append (Checked.append Top7067.verified Top7104.verified) (Checked.append Top7141.verified Top7178.verified)))
    (by decide +kernel)

theorem from7208to7507 : Interval 7208 7508 :=
  covered 7208 7508 (Checked.append (Checked.append (Checked.append Top7215.verified Top7252.verified) (Checked.append Top7295.verified Top7332.verified)) (Checked.append (Checked.append Top7369.verified Top7406.verified) (Checked.append Top7443.verified Top7480.verified)))
    (by decide +kernel)

theorem from7508to7517 : Interval 7508 7518 :=
  covered 7508 7518 Checked.nil
    (by decide +kernel)

theorem through7517 : Interval 0 7518 :=
  (Interval.join (Interval.join through6907 from6908to7207) (Interval.join from7208to7507 from7508to7517))

end EPI.Roster.Upper
