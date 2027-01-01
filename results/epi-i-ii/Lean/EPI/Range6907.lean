import EPI.StripIntervals
import EPI.Range6297
import EPI.FiveData.Nested.G6304
import EPI.FiveData.Nested.G6322
import EPI.FiveData.Nested.G6347
import EPI.FiveData.Nested.G6377
import EPI.FiveData.Nested.G6384
import EPI.FiveData.Nested.G6396
import EPI.FiveData.Nested.G6421
import EPI.FiveData.Nested.G6451
import EPI.FiveData.Nested.G6458
import EPI.FiveData.Nested.G6470
import EPI.FiveData.Nested.G6495
import EPI.FiveData.Nested.G6525
import EPI.FiveData.Nested.G6532
import EPI.FiveData.Nested.G6544
import EPI.FiveData.Nested.G6575
import EPI.FiveData.Nested.G6599
import EPI.FiveData.Nested.G6612
import EPI.FiveData.Nested.G6618
import EPI.FiveData.Nested.G6649
import EPI.FiveData.Nested.G6673
import EPI.FiveData.Nested.G6686
import EPI.FiveData.Nested.G6692
import EPI.FiveData.Nested.G6723
import EPI.FiveData.Nested.G6747
import EPI.FiveData.Nested.G6760
import EPI.FiveData.Nested.G6766
import EPI.FiveData.Nested.G6803
import EPI.FiveData.Nested.G6821
import EPI.FiveData.Nested.G6840
import EPI.FiveData.Nested.G6877
import EPI.FiveData.Nested.G6895

/-! Integer coverage from 6298 through 6907. -/
namespace EPI.Roster.Five
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem from6298to6494 : Interval 6298 6495 :=
  interval_of_checked 6298 6495
    (Checked.append (Checked.append (Checked.append G6304.verified G6322.verified) (Checked.append G6347.verified (Checked.append G6377.verified G6384.verified))) (Checked.append (Checked.append G6396.verified G6421.verified) (Checked.append G6451.verified (Checked.append G6458.verified G6470.verified))))
    (by decide +kernel)

theorem from6495to6685 : Interval 6495 6686 :=
  interval_of_checked 6495 6686
    (Checked.append (Checked.append (Checked.append G6495.verified G6525.verified) (Checked.append G6532.verified (Checked.append G6544.verified G6575.verified))) (Checked.append (Checked.append G6599.verified G6612.verified) (Checked.append G6618.verified (Checked.append G6649.verified G6673.verified))))
    (by decide +kernel)

theorem from6686to6894 : Interval 6686 6895 :=
  interval_of_checked 6686 6895
    (Checked.append (Checked.append (Checked.append G6686.verified G6692.verified) (Checked.append G6723.verified (Checked.append G6747.verified G6760.verified))) (Checked.append (Checked.append G6766.verified G6803.verified) (Checked.append G6821.verified (Checked.append G6840.verified G6877.verified))))
    (by decide +kernel)

theorem from6895to6907 : Interval 6895 6908 :=
  interval_of_checked 6895 6908
    G6895.verified
    (by decide +kernel)

theorem through6907 : Interval 1 6908 :=
  (Interval.join (Interval.join through6297 from6298to6494) (Interval.join from6495to6685 (Interval.join from6686to6894 from6895to6907)))

end EPI.Roster.Five
