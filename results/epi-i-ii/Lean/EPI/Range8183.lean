import EPI.StripIntervals
import EPI.Range7517
import EPI.FiveData.Nested.G7524
import EPI.FiveData.Nested.G7542
import EPI.FiveData.Nested.G7561
import EPI.FiveData.Nested.G7598
import EPI.FiveData.Nested.G7616
import EPI.FiveData.Nested.G7635
import EPI.FiveData.Nested.G7672
import EPI.FiveData.Nested.G7690
import EPI.FiveData.Nested.G7709
import EPI.FiveData.Nested.G7745
import EPI.FiveData.Nested.G7752
import EPI.FiveData.Nested.G7764
import EPI.FiveData.Nested.G7789
import EPI.FiveData.Nested.G7819
import EPI.FiveData.Nested.G7826
import EPI.FiveData.Nested.G7838
import EPI.FiveData.Nested.G7863
import EPI.FiveData.Nested.G7893
import EPI.FiveData.Nested.G7900
import EPI.FiveData.Nested.G7912
import EPI.FiveData.Nested.G7937
import EPI.FiveData.Nested.G7967
import EPI.FiveData.Nested.G7980
import EPI.FiveData.Nested.G7986
import EPI.FiveData.Nested.G8017
import EPI.FiveData.Nested.G8041
import EPI.FiveData.Nested.G8054
import EPI.FiveData.Nested.G8060
import EPI.FiveData.Nested.G8091
import EPI.FiveData.Nested.G8115
import EPI.FiveData.Nested.G8128
import EPI.FiveData.Nested.G8134
import EPI.FiveData.Nested.G8165

/-! Integer coverage from 7518 through 8183. -/
namespace EPI.Roster.Five
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem from7518to7751 : Interval 7518 7752 :=
  interval_of_checked 7518 7752
    (Checked.append (Checked.append (Checked.append G7524.verified G7542.verified) (Checked.append G7561.verified (Checked.append G7598.verified G7616.verified))) (Checked.append (Checked.append G7635.verified G7672.verified) (Checked.append G7690.verified (Checked.append G7709.verified G7745.verified))))
    (by decide +kernel)

theorem from7752to7936 : Interval 7752 7937 :=
  interval_of_checked 7752 7937
    (Checked.append (Checked.append (Checked.append G7752.verified G7764.verified) (Checked.append G7789.verified (Checked.append G7819.verified G7826.verified))) (Checked.append (Checked.append G7838.verified G7863.verified) (Checked.append G7893.verified (Checked.append G7900.verified G7912.verified))))
    (by decide +kernel)

theorem from7937to8127 : Interval 7937 8128 :=
  interval_of_checked 7937 8128
    (Checked.append (Checked.append (Checked.append G7937.verified G7967.verified) (Checked.append G7980.verified (Checked.append G7986.verified G8017.verified))) (Checked.append (Checked.append G8041.verified G8054.verified) (Checked.append G8060.verified (Checked.append G8091.verified G8115.verified))))
    (by decide +kernel)

theorem from8128to8183 : Interval 8128 8184 :=
  interval_of_checked 8128 8184
    (Checked.append G8128.verified (Checked.append G8134.verified G8165.verified))
    (by decide +kernel)

theorem through8183 : Interval 1 8184 :=
  (Interval.join (Interval.join through7517 from7518to7751) (Interval.join from7752to7936 (Interval.join from7937to8127 from8128to8183)))

end EPI.Roster.Five
