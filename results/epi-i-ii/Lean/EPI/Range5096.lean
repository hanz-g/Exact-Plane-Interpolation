import EPI.StripIntervals
import EPI.Range4214
import EPI.FiveData.Nested.G4221
import EPI.FiveData.Nested.G4233
import EPI.FiveData.Nested.G4258
import EPI.FiveData.Nested.G4288
import EPI.FiveData.Nested.G4295
import EPI.FiveData.Nested.G4307
import EPI.FiveData.Nested.G4332
import EPI.FiveData.Nested.G4362
import EPI.FiveData.Nested.G4369
import EPI.FiveData.Nested.G4381
import EPI.FiveData.Nested.G4406
import EPI.FiveData.Nested.G4436
import EPI.FiveData.Nested.G4443
import EPI.FiveData.Nested.G4455
import EPI.FiveData.Nested.G4486
import EPI.FiveData.Nested.G4510
import EPI.FiveData.Nested.G4523
import EPI.FiveData.Nested.G4529
import EPI.FiveData.Nested.G4560
import EPI.FiveData.Nested.G4584
import EPI.FiveData.Nested.G4597
import EPI.FiveData.Nested.G4603
import EPI.FiveData.Nested.G4634
import EPI.FiveData.Nested.G4658
import EPI.FiveData.Nested.G4671
import EPI.FiveData.Nested.G4677
import EPI.FiveData.Nested.G4714
import EPI.FiveData.Nested.G4732
import EPI.FiveData.Nested.G4751
import EPI.FiveData.Nested.G4788
import EPI.FiveData.Nested.G4806
import EPI.FiveData.Nested.G4825
import EPI.FiveData.Nested.G4862
import EPI.FiveData.Nested.G4880
import EPI.FiveData.Nested.G4899
import EPI.FiveData.Nested.G4935
import EPI.FiveData.Nested.G4942
import EPI.FiveData.Nested.G4954
import EPI.FiveData.Nested.G4979
import EPI.FiveData.Nested.G5009
import EPI.FiveData.Nested.G5016
import EPI.FiveData.Nested.G5028
import EPI.FiveData.Nested.G5053
import EPI.FiveData.Nested.G5083
import EPI.FiveData.Nested.G5090

/-! Integer coverage from 4215 through 5096. -/
namespace EPI.Roster.Five
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem from4215to4405 : Interval 4215 4406 :=
  interval_of_checked 4215 4406
    (Checked.append (Checked.append (Checked.append G4221.verified G4233.verified) (Checked.append G4258.verified (Checked.append G4288.verified G4295.verified))) (Checked.append (Checked.append G4307.verified G4332.verified) (Checked.append G4362.verified (Checked.append G4369.verified G4381.verified))))
    (by decide +kernel)

theorem from4406to4596 : Interval 4406 4597 :=
  interval_of_checked 4406 4597
    (Checked.append (Checked.append (Checked.append G4406.verified G4436.verified) (Checked.append G4443.verified (Checked.append G4455.verified G4486.verified))) (Checked.append (Checked.append G4510.verified G4523.verified) (Checked.append G4529.verified (Checked.append G4560.verified G4584.verified))))
    (by decide +kernel)

theorem from4597to4805 : Interval 4597 4806 :=
  interval_of_checked 4597 4806
    (Checked.append (Checked.append (Checked.append G4597.verified G4603.verified) (Checked.append G4634.verified (Checked.append G4658.verified G4671.verified))) (Checked.append (Checked.append G4677.verified G4714.verified) (Checked.append G4732.verified (Checked.append G4751.verified G4788.verified))))
    (by decide +kernel)

theorem from4806to5015 : Interval 4806 5016 :=
  interval_of_checked 4806 5016
    (Checked.append (Checked.append (Checked.append G4806.verified G4825.verified) (Checked.append G4862.verified (Checked.append G4880.verified G4899.verified))) (Checked.append (Checked.append G4935.verified G4942.verified) (Checked.append G4954.verified (Checked.append G4979.verified G5009.verified))))
    (by decide +kernel)

theorem from5016to5096 : Interval 5016 5097 :=
  interval_of_checked 5016 5097
    (Checked.append (Checked.append G5016.verified G5028.verified) (Checked.append G5053.verified (Checked.append G5083.verified G5090.verified)))
    (by decide +kernel)

theorem through5096 : Interval 1 5097 :=
  (Interval.join (Interval.join through4214 (Interval.join from4215to4405 from4406to4596)) (Interval.join from4597to4805 (Interval.join from4806to5015 from5016to5096)))

end EPI.Roster.Five
