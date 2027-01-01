import EPI.StripIntervals
import EPI.Range3000
import EPI.FiveData.Nested.G3001
import EPI.FiveData.Nested.G3013
import EPI.FiveData.Nested.G3038
import EPI.FiveData.Nested.G3068
import EPI.FiveData.Nested.G3081
import EPI.FiveData.Nested.G3087
import EPI.FiveData.Nested.G3118
import EPI.FiveData.Nested.G3142
import EPI.FiveData.Nested.G3155
import EPI.FiveData.Nested.G3161
import EPI.FiveData.Nested.G3192
import EPI.FiveData.Nested.G3216
import EPI.FiveData.Nested.G3229
import EPI.FiveData.Nested.G3235
import EPI.FiveData.Nested.G3266
import EPI.FiveData.Nested.G3290
import EPI.FiveData.Nested.G3309
import EPI.FiveData.Nested.G3346
import EPI.FiveData.Nested.G3364
import EPI.FiveData.Nested.G3383

/-! Integer coverage from 3001 through 3413. -/
namespace EPI.Roster.Five
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem from3001to3191 : Interval 3001 3192 :=
  interval_of_checked 3001 3192
    (Checked.append (Checked.append (Checked.append G3001.verified G3013.verified) (Checked.append G3038.verified (Checked.append G3068.verified G3081.verified))) (Checked.append (Checked.append G3087.verified G3118.verified) (Checked.append G3142.verified (Checked.append G3155.verified G3161.verified))))
    (by decide +kernel)

theorem from3192to3413 : Interval 3192 3414 :=
  interval_of_checked 3192 3414
    (Checked.append (Checked.append (Checked.append G3192.verified G3216.verified) (Checked.append G3229.verified (Checked.append G3235.verified G3266.verified))) (Checked.append (Checked.append G3290.verified G3309.verified) (Checked.append G3346.verified (Checked.append G3364.verified G3383.verified))))
    (by decide +kernel)

theorem through3413 : Interval 1 3414 :=
  (Interval.join through3000 (Interval.join from3001to3191 from3192to3413))

end EPI.Roster.Five
