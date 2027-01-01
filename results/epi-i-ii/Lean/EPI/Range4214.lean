import EPI.StripIntervals
import EPI.Range3413
import EPI.FiveData.Nested.G3420
import EPI.FiveData.Nested.G3438
import EPI.FiveData.Nested.G3457
import EPI.FiveData.Nested.G3494
import EPI.FiveData.Nested.G3512
import EPI.FiveData.Nested.G3537
import EPI.FiveData.Nested.G3567
import EPI.FiveData.Nested.G3574
import EPI.FiveData.Nested.G3586
import EPI.FiveData.Nested.G3611
import EPI.FiveData.Nested.G3641
import EPI.FiveData.Nested.G3648
import EPI.FiveData.Nested.G3660
import EPI.FiveData.Nested.G3685
import EPI.FiveData.Nested.G3715
import EPI.FiveData.Nested.G3722
import EPI.FiveData.Nested.G3734
import EPI.FiveData.Nested.G3765
import EPI.FiveData.Nested.G3789
import EPI.FiveData.Nested.G3802
import EPI.FiveData.Nested.G3808
import EPI.FiveData.Nested.G3839
import EPI.FiveData.Nested.G3863
import EPI.FiveData.Nested.G3876
import EPI.FiveData.Nested.G3882
import EPI.FiveData.Nested.G3913
import EPI.FiveData.Nested.G3937
import EPI.FiveData.Nested.G3950
import EPI.FiveData.Nested.G3956
import EPI.FiveData.Nested.G3993
import EPI.FiveData.Nested.G4011
import EPI.FiveData.Nested.G4030
import EPI.FiveData.Nested.G4067
import EPI.FiveData.Nested.G4085
import EPI.FiveData.Nested.G4104
import EPI.FiveData.Nested.G4141
import EPI.FiveData.Nested.G4159
import EPI.FiveData.Nested.G4178
import EPI.FiveData.Nested.G4214

/-! Integer coverage from 3414 through 4214. -/
namespace EPI.Roster.Five
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem from3414to3640 : Interval 3414 3641 :=
  interval_of_checked 3414 3641
    (Checked.append (Checked.append (Checked.append G3420.verified G3438.verified) (Checked.append G3457.verified (Checked.append G3494.verified G3512.verified))) (Checked.append (Checked.append G3537.verified G3567.verified) (Checked.append G3574.verified (Checked.append G3586.verified G3611.verified))))
    (by decide +kernel)

theorem from3641to3807 : Interval 3641 3808 :=
  interval_of_checked 3641 3808
    (Checked.append (Checked.append (Checked.append G3641.verified G3648.verified) (Checked.append G3660.verified (Checked.append G3685.verified G3715.verified))) (Checked.append (Checked.append G3722.verified G3734.verified) (Checked.append G3765.verified (Checked.append G3789.verified G3802.verified))))
    (by decide +kernel)

theorem from3808to4010 : Interval 3808 4011 :=
  interval_of_checked 3808 4011
    (Checked.append (Checked.append (Checked.append G3808.verified G3839.verified) (Checked.append G3863.verified (Checked.append G3876.verified G3882.verified))) (Checked.append (Checked.append G3913.verified G3937.verified) (Checked.append G3950.verified (Checked.append G3956.verified G3993.verified))))
    (by decide +kernel)

theorem from4011to4214 : Interval 4011 4215 :=
  interval_of_checked 4011 4215
    (Checked.append (Checked.append (Checked.append G4011.verified G4030.verified) (Checked.append G4067.verified G4085.verified)) (Checked.append (Checked.append G4104.verified G4141.verified) (Checked.append G4159.verified (Checked.append G4178.verified G4214.verified))))
    (by decide +kernel)

theorem through4214 : Interval 1 4215 :=
  (Interval.join (Interval.join through3413 from3414to3640) (Interval.join from3641to3807 (Interval.join from3808to4010 from4011to4214)))

end EPI.Roster.Five
