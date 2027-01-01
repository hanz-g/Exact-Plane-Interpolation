import EPI.StripIntervals
import EPI.Range5096
import EPI.FiveData.Nested.G5102
import EPI.FiveData.Nested.G5127
import EPI.FiveData.Nested.G5157
import EPI.FiveData.Nested.G5170
import EPI.FiveData.Nested.G5176
import EPI.FiveData.Nested.G5207
import EPI.FiveData.Nested.G5231
import EPI.FiveData.Nested.G5244
import EPI.FiveData.Nested.G5250
import EPI.FiveData.Nested.G5281
import EPI.FiveData.Nested.G5305
import EPI.FiveData.Nested.G5318
import EPI.FiveData.Nested.G5324
import EPI.FiveData.Nested.G5355
import EPI.FiveData.Nested.G5379
import EPI.FiveData.Nested.G5398
import EPI.FiveData.Nested.G5435
import EPI.FiveData.Nested.G5453
import EPI.FiveData.Nested.G5472
import EPI.FiveData.Nested.G5509
import EPI.FiveData.Nested.G5527
import EPI.FiveData.Nested.G5546
import EPI.FiveData.Nested.G5583
import EPI.FiveData.Nested.G5601
import EPI.FiveData.Nested.G5626
import EPI.FiveData.Nested.G5656
import EPI.FiveData.Nested.G5663
import EPI.FiveData.Nested.G5675
import EPI.FiveData.Nested.G5700
import EPI.FiveData.Nested.G5730
import EPI.FiveData.Nested.G5737
import EPI.FiveData.Nested.G5749
import EPI.FiveData.Nested.G5774

/-! Integer coverage from 5097 through 5798. -/
namespace EPI.Roster.Five
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem from5097to5304 : Interval 5097 5305 :=
  interval_of_checked 5097 5305
    (Checked.append (Checked.append (Checked.append G5102.verified G5127.verified) (Checked.append G5157.verified (Checked.append G5170.verified G5176.verified))) (Checked.append (Checked.append G5207.verified G5231.verified) (Checked.append G5244.verified (Checked.append G5250.verified G5281.verified))))
    (by decide +kernel)

theorem from5305to5526 : Interval 5305 5527 :=
  interval_of_checked 5305 5527
    (Checked.append (Checked.append (Checked.append G5305.verified G5318.verified) (Checked.append G5324.verified (Checked.append G5355.verified G5379.verified))) (Checked.append (Checked.append G5398.verified G5435.verified) (Checked.append G5453.verified (Checked.append G5472.verified G5509.verified))))
    (by decide +kernel)

theorem from5527to5736 : Interval 5527 5737 :=
  interval_of_checked 5527 5737
    (Checked.append (Checked.append (Checked.append G5527.verified G5546.verified) (Checked.append G5583.verified (Checked.append G5601.verified G5626.verified))) (Checked.append (Checked.append G5656.verified G5663.verified) (Checked.append G5675.verified (Checked.append G5700.verified G5730.verified))))
    (by decide +kernel)

theorem from5737to5798 : Interval 5737 5799 :=
  interval_of_checked 5737 5799
    (Checked.append G5737.verified (Checked.append G5749.verified G5774.verified))
    (by decide +kernel)

theorem through5798 : Interval 1 5799 :=
  (Interval.join (Interval.join through5096 from5097to5304) (Interval.join from5305to5526 (Interval.join from5527to5736 from5737to5798)))

end EPI.Roster.Five
