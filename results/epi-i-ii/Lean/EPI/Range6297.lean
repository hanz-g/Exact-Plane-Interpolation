import EPI.StripIntervals
import EPI.Range5798
import EPI.FiveData.Nested.G5804
import EPI.FiveData.Nested.G5811
import EPI.FiveData.Nested.G5823
import EPI.FiveData.Nested.G5848
import EPI.FiveData.Nested.G5878
import EPI.FiveData.Nested.G5891
import EPI.FiveData.Nested.G5897
import EPI.FiveData.Nested.G5928
import EPI.FiveData.Nested.G5952
import EPI.FiveData.Nested.G5965
import EPI.FiveData.Nested.G5971
import EPI.FiveData.Nested.G6002
import EPI.FiveData.Nested.G6026
import EPI.FiveData.Nested.G6039
import EPI.FiveData.Nested.G6045
import EPI.FiveData.Nested.G6076
import EPI.FiveData.Nested.G6100
import EPI.FiveData.Nested.G6119
import EPI.FiveData.Nested.G6156
import EPI.FiveData.Nested.G6174
import EPI.FiveData.Nested.G6193
import EPI.FiveData.Nested.G6230
import EPI.FiveData.Nested.G6248
import EPI.FiveData.Nested.G6267

/-! Integer coverage from 5799 through 6297. -/
namespace EPI.Roster.Five
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem from5799to5970 : Interval 5799 5971 :=
  interval_of_checked 5799 5971
    (Checked.append (Checked.append (Checked.append G5804.verified G5811.verified) (Checked.append G5823.verified (Checked.append G5848.verified G5878.verified))) (Checked.append (Checked.append G5891.verified G5897.verified) (Checked.append G5928.verified (Checked.append G5952.verified G5965.verified))))
    (by decide +kernel)

theorem from5971to6192 : Interval 5971 6193 :=
  interval_of_checked 5971 6193
    (Checked.append (Checked.append (Checked.append G5971.verified G6002.verified) (Checked.append G6026.verified (Checked.append G6039.verified G6045.verified))) (Checked.append (Checked.append G6076.verified G6100.verified) (Checked.append G6119.verified (Checked.append G6156.verified G6174.verified))))
    (by decide +kernel)

theorem from6193to6297 : Interval 6193 6298 :=
  interval_of_checked 6193 6298
    (Checked.append (Checked.append G6193.verified G6230.verified) (Checked.append G6248.verified G6267.verified))
    (by decide +kernel)

theorem through6297 : Interval 1 6298 :=
  (Interval.join (Interval.join through5798 from5799to5970) (Interval.join from5971to6192 from6193to6297))

end EPI.Roster.Five
