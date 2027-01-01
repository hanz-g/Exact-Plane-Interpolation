import EPI.UpperIntervals
import EPI.FiveData.Above.Top26
import EPI.FiveData.Above.Top27
import EPI.FiveData.Above.Top28
import EPI.FiveData.Above.Top29
import EPI.FiveData.Above.Top30
import EPI.FiveData.Above.Top31
import EPI.FiveData.Above.Top32
import EPI.FiveData.Above.Top34
import EPI.FiveData.Above.Top49
import EPI.FiveData.Above.Top51
import EPI.FiveData.Above.Top53
import EPI.FiveData.Above.Top68
import EPI.FiveData.Above.Top70
import EPI.FiveData.Above.Top87
import EPI.FiveData.Above.Top89
import EPI.FiveData.Above.Top104
import EPI.FiveData.Above.Top106
import EPI.FiveData.Above.Top123
import EPI.FiveData.Above.Top125
import EPI.FiveData.Above.Top142
import EPI.FiveData.Above.Top161
import EPI.FiveData.Above.Top178
import EPI.FiveData.Above.Top197
import EPI.FiveData.Above.Top227
import EPI.FiveData.Above.Top455
import EPI.FiveData.Above.Top683
import EPI.FiveData.Above.Top911
import EPI.FiveData.Above.Top1139
import EPI.FiveData.Above.Top1367
import EPI.FiveData.Above.Top1595
import EPI.FiveData.Above.Top1632
import EPI.FiveData.Above.Top1823
import EPI.FiveData.Above.Top1860
import EPI.FiveData.Above.Top2051
import EPI.FiveData.Above.Top2088
import EPI.FiveData.Above.Top2279
import EPI.FiveData.Above.Top2316

namespace EPI.Roster.Upper
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem from26to325 : Interval 26 326 :=
  covered 26 326 (Checked.append (Checked.append (Checked.append (Checked.append Top26.verified (Checked.append Top27.verified Top28.verified)) (Checked.append Top29.verified (Checked.append Top30.verified Top31.verified))) (Checked.append (Checked.append Top32.verified (Checked.append Top34.verified Top49.verified)) (Checked.append Top51.verified (Checked.append Top53.verified Top68.verified)))) (Checked.append (Checked.append (Checked.append Top70.verified (Checked.append Top87.verified Top89.verified)) (Checked.append Top104.verified (Checked.append Top106.verified Top123.verified))) (Checked.append (Checked.append Top125.verified (Checked.append Top142.verified Top161.verified)) (Checked.append Top178.verified (Checked.append Top197.verified Top227.verified)))))
    (by decide +kernel)

theorem from326to625 : Interval 326 626 :=
  covered 326 626 Top455.verified
    (by decide +kernel)

theorem from626to925 : Interval 626 926 :=
  covered 626 926 (Checked.append Top683.verified Top911.verified)
    (by decide +kernel)

theorem from926to1225 : Interval 926 1226 :=
  covered 926 1226 Top1139.verified
    (by decide +kernel)

theorem from1226to1525 : Interval 1226 1526 :=
  covered 1226 1526 Top1367.verified
    (by decide +kernel)

theorem from1526to1825 : Interval 1526 1826 :=
  covered 1526 1826 (Checked.append Top1595.verified (Checked.append Top1632.verified Top1823.verified))
    (by decide +kernel)

theorem from1826to2125 : Interval 1826 2126 :=
  covered 1826 2126 (Checked.append Top1860.verified (Checked.append Top2051.verified Top2088.verified))
    (by decide +kernel)

theorem from2126to2425 : Interval 2126 2426 :=
  covered 2126 2426 (Checked.append Top2279.verified Top2316.verified)
    (by decide +kernel)

theorem from2426to2500 : Interval 2426 2501 :=
  covered 2426 2501 Checked.nil
    (by decide +kernel)

theorem through2500 : Interval 0 2501 :=
  (Interval.join (Interval.join (Interval.join start from26to325) (Interval.join from326to625 (Interval.join from626to925 from926to1225))) (Interval.join (Interval.join from1226to1525 from1526to1825) (Interval.join from1826to2125 (Interval.join from2126to2425 from2426to2500))))

end EPI.Roster.Upper
