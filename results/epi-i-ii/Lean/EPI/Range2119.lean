import EPI.StripIntervals
import EPI.FiveData.Nested.G36
import EPI.FiveData.Nested.G55
import EPI.FiveData.Nested.G80
import EPI.FiveData.Nested.G110
import EPI.FiveData.Nested.G117
import EPI.FiveData.Nested.G129
import EPI.FiveData.Nested.G154
import EPI.FiveData.Nested.G184
import EPI.FiveData.Nested.G191
import EPI.FiveData.Nested.G203
import EPI.FiveData.Nested.G228
import EPI.FiveData.Nested.G258
import EPI.FiveData.Nested.G271
import EPI.FiveData.Nested.G277
import EPI.FiveData.Nested.G308
import EPI.FiveData.Nested.G332
import EPI.FiveData.Nested.G345
import EPI.FiveData.Nested.G351
import EPI.FiveData.Nested.G382
import EPI.FiveData.Nested.G406
import EPI.FiveData.Nested.G419
import EPI.FiveData.Nested.G425
import EPI.FiveData.Nested.G456
import EPI.FiveData.Nested.G480
import EPI.FiveData.Nested.G499
import EPI.FiveData.Nested.G536
import EPI.FiveData.Nested.G554
import EPI.FiveData.Nested.G573
import EPI.FiveData.Nested.G610
import EPI.FiveData.Nested.G628
import EPI.FiveData.Nested.G647
import EPI.FiveData.Nested.G684
import EPI.FiveData.Nested.G702
import EPI.FiveData.Nested.G727
import EPI.FiveData.Nested.G757
import EPI.FiveData.Nested.G764
import EPI.FiveData.Nested.G776
import EPI.FiveData.Nested.G801
import EPI.FiveData.Nested.G831
import EPI.FiveData.Nested.G838
import EPI.FiveData.Nested.G850
import EPI.FiveData.Nested.G875
import EPI.FiveData.Nested.G905
import EPI.FiveData.Nested.G912
import EPI.FiveData.Nested.G924
import EPI.FiveData.Nested.G955
import EPI.FiveData.Nested.G979
import EPI.FiveData.Nested.G992
import EPI.FiveData.Nested.G998
import EPI.FiveData.Nested.G1029
import EPI.FiveData.Nested.G1053
import EPI.FiveData.Nested.G1066
import EPI.FiveData.Nested.G1072
import EPI.FiveData.Nested.G1103
import EPI.FiveData.Nested.G1127
import EPI.FiveData.Nested.G1140
import EPI.FiveData.Nested.G1146
import EPI.FiveData.Nested.G1183
import EPI.FiveData.Nested.G1201
import EPI.FiveData.Nested.G1220
import EPI.FiveData.Nested.G1257
import EPI.FiveData.Nested.G1275
import EPI.FiveData.Nested.G1294
import EPI.FiveData.Nested.G1331
import EPI.FiveData.Nested.G1349
import EPI.FiveData.Nested.G1368
import EPI.FiveData.Nested.G1404
import EPI.FiveData.Nested.G1411
import EPI.FiveData.Nested.G1423
import EPI.FiveData.Nested.G1448
import EPI.FiveData.Nested.G1478
import EPI.FiveData.Nested.G1485
import EPI.FiveData.Nested.G1497
import EPI.FiveData.Nested.G1522
import EPI.FiveData.Nested.G1552
import EPI.FiveData.Nested.G1559
import EPI.FiveData.Nested.G1571
import EPI.FiveData.Nested.G1596
import EPI.FiveData.Nested.G1626
import EPI.FiveData.Nested.G1633
import EPI.FiveData.Nested.G1645
import EPI.FiveData.Nested.G1676
import EPI.FiveData.Nested.G1700
import EPI.FiveData.Nested.G1713
import EPI.FiveData.Nested.G1719
import EPI.FiveData.Nested.G1750
import EPI.FiveData.Nested.G1774
import EPI.FiveData.Nested.G1787
import EPI.FiveData.Nested.G1793
import EPI.FiveData.Nested.G1824
import EPI.FiveData.Nested.G1848
import EPI.FiveData.Nested.G1861
import EPI.FiveData.Nested.G1867
import EPI.FiveData.Nested.G1904
import EPI.FiveData.Nested.G1922
import EPI.FiveData.Nested.G1941
import EPI.FiveData.Nested.G1978
import EPI.FiveData.Nested.G1996
import EPI.FiveData.Nested.G2015
import EPI.FiveData.Nested.G2052
import EPI.FiveData.Nested.G2070
import EPI.FiveData.Nested.G2089

/-! Integer coverage from 1 through 2119. -/
namespace EPI.Roster.Five
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem from1to227 : Interval 1 228 :=
  interval_of_checked 1 228
    (Checked.append (Checked.append (Checked.append shifted_seven G36.verified) (Checked.append G55.verified (Checked.append G80.verified G110.verified))) (Checked.append (Checked.append G117.verified (Checked.append G129.verified G154.verified)) (Checked.append G184.verified (Checked.append G191.verified G203.verified))))
    (by decide +kernel)

theorem from228to418 : Interval 228 419 :=
  interval_of_checked 228 419
    (Checked.append (Checked.append (Checked.append G228.verified G258.verified) (Checked.append G271.verified (Checked.append G277.verified G308.verified))) (Checked.append (Checked.append G332.verified G345.verified) (Checked.append G351.verified (Checked.append G382.verified G406.verified))))
    (by decide +kernel)

theorem from419to646 : Interval 419 647 :=
  interval_of_checked 419 647
    (Checked.append (Checked.append (Checked.append G419.verified G425.verified) (Checked.append G456.verified (Checked.append G480.verified G499.verified))) (Checked.append (Checked.append G536.verified G554.verified) (Checked.append G573.verified (Checked.append G610.verified G628.verified))))
    (by decide +kernel)

theorem from647to849 : Interval 647 850 :=
  interval_of_checked 647 850
    (Checked.append (Checked.append (Checked.append G647.verified G684.verified) (Checked.append G702.verified (Checked.append G727.verified G757.verified))) (Checked.append (Checked.append G764.verified G776.verified) (Checked.append G801.verified (Checked.append G831.verified G838.verified))))
    (by decide +kernel)

theorem from850to1052 : Interval 850 1053 :=
  interval_of_checked 850 1053
    (Checked.append (Checked.append (Checked.append G850.verified G875.verified) (Checked.append G905.verified (Checked.append G912.verified G924.verified))) (Checked.append (Checked.append G955.verified G979.verified) (Checked.append G992.verified (Checked.append G998.verified G1029.verified))))
    (by decide +kernel)

theorem from1053to1256 : Interval 1053 1257 :=
  interval_of_checked 1053 1257
    (Checked.append (Checked.append (Checked.append G1053.verified G1066.verified) (Checked.append G1072.verified (Checked.append G1103.verified G1127.verified))) (Checked.append (Checked.append G1140.verified G1146.verified) (Checked.append G1183.verified (Checked.append G1201.verified G1220.verified))))
    (by decide +kernel)

theorem from1257to1477 : Interval 1257 1478 :=
  interval_of_checked 1257 1478
    (Checked.append (Checked.append (Checked.append G1257.verified G1275.verified) (Checked.append G1294.verified (Checked.append G1331.verified G1349.verified))) (Checked.append (Checked.append G1368.verified G1404.verified) (Checked.append G1411.verified (Checked.append G1423.verified G1448.verified))))
    (by decide +kernel)

theorem from1478to1644 : Interval 1478 1645 :=
  interval_of_checked 1478 1645
    (Checked.append (Checked.append (Checked.append G1478.verified G1485.verified) (Checked.append G1497.verified (Checked.append G1522.verified G1552.verified))) (Checked.append (Checked.append G1559.verified G1571.verified) (Checked.append G1596.verified (Checked.append G1626.verified G1633.verified))))
    (by decide +kernel)

theorem from1645to1847 : Interval 1645 1848 :=
  interval_of_checked 1645 1848
    (Checked.append (Checked.append (Checked.append G1645.verified G1676.verified) (Checked.append G1700.verified (Checked.append G1713.verified G1719.verified))) (Checked.append (Checked.append G1750.verified G1774.verified) (Checked.append G1787.verified (Checked.append G1793.verified G1824.verified))))
    (by decide +kernel)

theorem from1848to2069 : Interval 1848 2070 :=
  interval_of_checked 1848 2070
    (Checked.append (Checked.append (Checked.append G1848.verified G1861.verified) (Checked.append G1867.verified (Checked.append G1904.verified G1922.verified))) (Checked.append (Checked.append G1941.verified G1978.verified) (Checked.append G1996.verified (Checked.append G2015.verified G2052.verified))))
    (by decide +kernel)

theorem from2070to2119 : Interval 2070 2120 :=
  interval_of_checked 2070 2120
    (Checked.append G2070.verified G2089.verified)
    (by decide +kernel)

theorem through2119 : Interval 1 2120 :=
  (Interval.join (Interval.join (Interval.join from1to227 from228to418) (Interval.join from419to646 (Interval.join from647to849 from850to1052))) (Interval.join (Interval.join from1053to1256 (Interval.join from1257to1477 from1478to1644)) (Interval.join from1645to1847 (Interval.join from1848to2069 from2070to2119))))

end EPI.Roster.Five
