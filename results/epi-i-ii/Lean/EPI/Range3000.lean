import EPI.StripIntervals
import EPI.Range2119
import EPI.FiveData.Nested.G2125
import EPI.FiveData.Nested.G2132
import EPI.FiveData.Nested.G2144
import EPI.FiveData.Nested.G2169
import EPI.FiveData.Nested.G2199
import EPI.FiveData.Nested.G2206
import EPI.FiveData.Nested.G2218
import EPI.FiveData.Nested.G2243
import EPI.FiveData.Nested.G2273
import EPI.FiveData.Nested.G2280
import EPI.FiveData.Nested.G2292
import EPI.FiveData.Nested.G2317
import EPI.FiveData.Nested.G2347
import EPI.FiveData.Nested.G2360
import EPI.FiveData.Nested.G2366
import EPI.FiveData.Nested.G2397
import EPI.FiveData.Nested.G2421
import EPI.FiveData.Nested.G2434
import EPI.FiveData.Nested.G2440
import EPI.FiveData.Nested.G2471
import EPI.FiveData.Nested.G2495
import EPI.FiveData.Nested.G2508
import EPI.FiveData.Nested.G2514
import EPI.FiveData.Nested.G2545
import EPI.FiveData.Nested.G2569
import EPI.FiveData.Nested.G2588
import EPI.FiveData.Nested.G2625
import EPI.FiveData.Nested.G2643
import EPI.FiveData.Nested.G2662
import EPI.FiveData.Nested.G2699
import EPI.FiveData.Nested.G2717
import EPI.FiveData.Nested.G2736
import EPI.FiveData.Nested.G2773
import EPI.FiveData.Nested.G2791
import EPI.FiveData.Nested.G2816
import EPI.FiveData.Nested.G2846
import EPI.FiveData.Nested.G2853
import EPI.FiveData.Nested.G2865
import EPI.FiveData.Nested.G2890
import EPI.FiveData.Nested.G2920
import EPI.FiveData.Nested.G2927
import EPI.FiveData.Nested.G2939
import EPI.FiveData.Nested.G2964
import EPI.FiveData.Nested.G2994

/-! Integer coverage from 2120 through 3000. -/
namespace EPI.Roster.Five
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem from2120to2291 : Interval 2120 2292 :=
  interval_of_checked 2120 2292
    (Checked.append (Checked.append (Checked.append G2125.verified G2132.verified) (Checked.append G2144.verified (Checked.append G2169.verified G2199.verified))) (Checked.append (Checked.append G2206.verified G2218.verified) (Checked.append G2243.verified (Checked.append G2273.verified G2280.verified))))
    (by decide +kernel)

theorem from2292to2494 : Interval 2292 2495 :=
  interval_of_checked 2292 2495
    (Checked.append (Checked.append (Checked.append G2292.verified G2317.verified) (Checked.append G2347.verified (Checked.append G2360.verified G2366.verified))) (Checked.append (Checked.append G2397.verified G2421.verified) (Checked.append G2434.verified (Checked.append G2440.verified G2471.verified))))
    (by decide +kernel)

theorem from2495to2716 : Interval 2495 2717 :=
  interval_of_checked 2495 2717
    (Checked.append (Checked.append (Checked.append G2495.verified G2508.verified) (Checked.append G2514.verified (Checked.append G2545.verified G2569.verified))) (Checked.append (Checked.append G2588.verified G2625.verified) (Checked.append G2643.verified (Checked.append G2662.verified G2699.verified))))
    (by decide +kernel)

theorem from2717to2926 : Interval 2717 2927 :=
  interval_of_checked 2717 2927
    (Checked.append (Checked.append (Checked.append G2717.verified G2736.verified) (Checked.append G2773.verified (Checked.append G2791.verified G2816.verified))) (Checked.append (Checked.append G2846.verified G2853.verified) (Checked.append G2865.verified (Checked.append G2890.verified G2920.verified))))
    (by decide +kernel)

theorem from2927to3000 : Interval 2927 3001 :=
  interval_of_checked 2927 3001
    (Checked.append (Checked.append G2927.verified G2939.verified) (Checked.append G2964.verified G2994.verified))
    (by decide +kernel)

theorem through3000 : Interval 1 3001 :=
  (Interval.join (Interval.join through2119 (Interval.join from2120to2291 from2292to2494)) (Interval.join from2495to2716 (Interval.join from2717to2926 from2927to3000)))

end EPI.Roster.Five
