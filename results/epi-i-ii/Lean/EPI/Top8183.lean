import EPI.UpperIntervals
import EPI.FiveData.Above.Top7523
import EPI.FiveData.Above.Top7560
import EPI.FiveData.Above.Top7597
import EPI.FiveData.Above.Top7634
import EPI.FiveData.Above.Top7671
import EPI.FiveData.Above.Top7708
import EPI.FiveData.Above.Top7751
import EPI.FiveData.Above.Top7788
import EPI.FiveData.Above.Top7825
import EPI.FiveData.Above.Top7862
import EPI.FiveData.Above.Top7899
import EPI.FiveData.Above.Top7936
import EPI.FiveData.Above.Top7979
import EPI.FiveData.Above.Top8016
import EPI.FiveData.Above.Top8053
import EPI.FiveData.Above.Top8090
import EPI.FiveData.Above.Top8127
import EPI.FiveData.Above.Top8164
import EPI.Top7517

namespace EPI.Roster.Upper
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem from7518to7817 : Interval 7518 7818 :=
  covered 7518 7818 (Checked.append (Checked.append (Checked.append Top7523.verified Top7560.verified) (Checked.append Top7597.verified Top7634.verified)) (Checked.append (Checked.append Top7671.verified Top7708.verified) (Checked.append Top7751.verified Top7788.verified)))
    (by decide +kernel)

theorem from7818to8117 : Interval 7818 8118 :=
  covered 7818 8118 (Checked.append (Checked.append (Checked.append Top7825.verified Top7862.verified) (Checked.append Top7899.verified Top7936.verified)) (Checked.append (Checked.append Top7979.verified Top8016.verified) (Checked.append Top8053.verified Top8090.verified)))
    (by decide +kernel)

theorem from8118to8183 : Interval 8118 8184 :=
  covered 8118 8184 (Checked.append Top8127.verified Top8164.verified)
    (by decide +kernel)

theorem through8183 : Interval 0 8184 :=
  (Interval.join (Interval.join through7517 from7518to7817) (Interval.join from7818to8117 from8118to8183))

end EPI.Roster.Upper
