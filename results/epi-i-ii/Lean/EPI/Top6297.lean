import EPI.UpperIntervals
import EPI.FiveData.Above.Top5810
import EPI.FiveData.Above.Top5847
import EPI.FiveData.Above.Top5927
import EPI.FiveData.Above.Top5964
import EPI.FiveData.Above.Top6001
import EPI.FiveData.Above.Top6038
import EPI.FiveData.Above.Top6075
import EPI.FiveData.Above.Top6155
import EPI.FiveData.Above.Top6192
import EPI.FiveData.Above.Top6229
import EPI.FiveData.Above.Top6266
import EPI.Top5798

namespace EPI.Roster.Upper
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem from5799to6098 : Interval 5799 6099 :=
  covered 5799 6099 (Checked.append (Checked.append Top5810.verified (Checked.append Top5847.verified Top5927.verified)) (Checked.append (Checked.append Top5964.verified Top6001.verified) (Checked.append Top6038.verified Top6075.verified)))
    (by decide +kernel)

theorem from6099to6297 : Interval 6099 6298 :=
  covered 6099 6298 (Checked.append (Checked.append Top6155.verified Top6192.verified) (Checked.append Top6229.verified Top6266.verified))
    (by decide +kernel)

theorem through6297 : Interval 0 6298 :=
  (Interval.join through5798 (Interval.join from5799to6098 from6099to6297))

end EPI.Roster.Upper
