import EPI.StripIntervals
import EPI.Range6907
import EPI.FiveData.Nested.G6914
import EPI.FiveData.Nested.G6951
import EPI.FiveData.Nested.G6969
import EPI.FiveData.Nested.G6988
import EPI.FiveData.Nested.G7024
import EPI.FiveData.Nested.G7031
import EPI.FiveData.Nested.G7043
import EPI.FiveData.Nested.G7068
import EPI.FiveData.Nested.G7098
import EPI.FiveData.Nested.G7105
import EPI.FiveData.Nested.G7117
import EPI.FiveData.Nested.G7142
import EPI.FiveData.Nested.G7172
import EPI.FiveData.Nested.G7179
import EPI.FiveData.Nested.G7191
import EPI.FiveData.Nested.G7216
import EPI.FiveData.Nested.G7246
import EPI.FiveData.Nested.G7253
import EPI.FiveData.Nested.G7265
import EPI.FiveData.Nested.G7296
import EPI.FiveData.Nested.G7320
import EPI.FiveData.Nested.G7333
import EPI.FiveData.Nested.G7339
import EPI.FiveData.Nested.G7370
import EPI.FiveData.Nested.G7394
import EPI.FiveData.Nested.G7407
import EPI.FiveData.Nested.G7413
import EPI.FiveData.Nested.G7444
import EPI.FiveData.Nested.G7468
import EPI.FiveData.Nested.G7481
import EPI.FiveData.Nested.G7487

/-! Integer coverage from 6908 through 7517. -/
namespace EPI.Roster.Five
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem from6908to7116 : Interval 6908 7117 :=
  interval_of_checked 6908 7117
    (Checked.append (Checked.append (Checked.append G6914.verified G6951.verified) (Checked.append G6969.verified (Checked.append G6988.verified G7024.verified))) (Checked.append (Checked.append G7031.verified G7043.verified) (Checked.append G7068.verified (Checked.append G7098.verified G7105.verified))))
    (by decide +kernel)

theorem from7117to7319 : Interval 7117 7320 :=
  interval_of_checked 7117 7320
    (Checked.append (Checked.append (Checked.append G7117.verified G7142.verified) (Checked.append G7172.verified (Checked.append G7179.verified G7191.verified))) (Checked.append (Checked.append G7216.verified G7246.verified) (Checked.append G7253.verified (Checked.append G7265.verified G7296.verified))))
    (by decide +kernel)

theorem from7320to7486 : Interval 7320 7487 :=
  interval_of_checked 7320 7487
    (Checked.append (Checked.append (Checked.append G7320.verified G7333.verified) (Checked.append G7339.verified (Checked.append G7370.verified G7394.verified))) (Checked.append (Checked.append G7407.verified G7413.verified) (Checked.append G7444.verified (Checked.append G7468.verified G7481.verified))))
    (by decide +kernel)

theorem from7487to7517 : Interval 7487 7518 :=
  interval_of_checked 7487 7518
    G7487.verified
    (by decide +kernel)

theorem through7517 : Interval 1 7518 :=
  (Interval.join (Interval.join through6907 from6908to7116) (Interval.join from7117to7319 (Interval.join from7320to7486 from7487to7517)))

end EPI.Roster.Five
