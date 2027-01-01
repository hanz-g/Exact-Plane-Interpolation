import EPI.MiddleData.J00001
import EPI.MiddleData.J04443
import EPI.MiddleData.J07628
import EPI.MiddleData.J08184
import EPI.MiddleData.J10093
import EPI.MiddleData.J11689
import EPI.MiddleData.J13094
import EPI.MiddleData.J14358
import EPI.MiddleData.J15504
import EPI.MiddleData.J16576
import EPI.MiddleData.J17580
import EPI.MiddleData.J18529
import EPI.MiddleData.J19435
import EPI.MiddleData.J20298
import EPI.MiddleData.J21118
import EPI.MiddleData.J21919
import EPI.MiddleData.J22671
import EPI.MiddleData.J23410
import EPI.MiddleData.J24131
import EPI.MiddleData.J24809
import EPI.MiddleData.J25487
import EPI.MiddleData.J26158
import EPI.MiddleData.J26775
import EPI.MiddleData.J27391
import EPI.MiddleData.J28007
import EPI.MiddleData.J28623
import EPI.MiddleData.J29184
import EPI.MiddleData.J29739
import EPI.MiddleData.J30293
import EPI.MiddleData.J30848
import EPI.MiddleData.J31402
import EPI.MiddleData.J31951
import EPI.MiddleData.J32444
import EPI.MiddleData.J32937
import EPI.MiddleData.J33430
import EPI.MiddleData.J33923
import EPI.MiddleData.J34416
import EPI.MiddleData.J34909
import EPI.MiddleData.J35402
import EPI.MiddleData.J35895
import EPI.MiddleData.J36326
import EPI.MiddleData.J36757
import EPI.MiddleData.J37189
import EPI.MiddleData.J37620
import EPI.MiddleData.J38052
import EPI.MiddleData.J38483
import EPI.MiddleData.J38914
import EPI.MiddleData.J39346
import EPI.MiddleData.J39777
import EPI.MiddleData.J40208
import EPI.MiddleData.J40640
import EPI.MiddleData.J41065
import EPI.MiddleData.J41435
import EPI.MiddleData.J41804
import EPI.MiddleData.J42174
import EPI.MiddleData.J42544
import EPI.MiddleData.J42914
import EPI.MiddleData.J43283
import EPI.MiddleData.J43653
import EPI.MiddleData.J44023
import EPI.MiddleData.J44393
import EPI.MiddleData.J44762
import EPI.MiddleData.J45132
import EPI.MiddleData.J45502
import EPI.MiddleData.J45871
import EPI.MiddleData.J46241
import EPI.MiddleData.J46611
import EPI.MiddleData.J46981
import EPI.MiddleData.J47350
import EPI.MiddleData.J47720
import EPI.MiddleData.J48047
import EPI.MiddleData.J48355
import EPI.MiddleData.J48663
import EPI.MiddleData.J48971
import EPI.MiddleData.J49279
import EPI.MiddleData.J49587
import EPI.MiddleData.J49895
import EPI.MiddleData.J50204
import EPI.MiddleData.J50512
import EPI.MiddleData.J50820
import EPI.MiddleData.J51128
import EPI.MiddleData.J51436
import EPI.MiddleData.J51744
import EPI.MiddleData.J52052
import EPI.MiddleData.J52360
import EPI.MiddleData.J52668
import EPI.MiddleData.J52977
import EPI.MiddleData.J53285
import EPI.MiddleData.J53593
import EPI.MiddleData.J53901
import EPI.MiddleData.J54209
import EPI.MiddleData.J54517
import EPI.MiddleData.J54825
import EPI.MiddleData.J55133
import EPI.MiddleData.J55442
import EPI.MiddleData.J55750
import EPI.MiddleData.J56058
import EPI.MiddleData.J56366
import EPI.MiddleData.J56674
import EPI.MiddleData.J56982
import EPI.MiddleData.J57290
import EPI.MiddleData.J57561
import EPI.MiddleData.J57808
import EPI.MiddleData.J58054
import EPI.MiddleData.J58301
import EPI.MiddleData.J58547
import EPI.MiddleData.J58794
import EPI.MiddleData.J59040
import EPI.MiddleData.J59287
import EPI.MiddleData.J59533
import EPI.MiddleData.J59780

namespace EPI.Tail.Middle.One
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 65536

theorem small_table : Done 1 8184 1328 499 0 165180 :=
  (Done.add joint1 (Done.add joint4443 joint7628))

theorem large_table : Done 8184 60000 8408 0 5 10983760 :=
  (Done.add (Done.add (Done.add (Done.add (Done.add (Done.add joint8184 (Done.add joint10093 joint11689)) (Done.add joint13094 (Done.add joint14358 joint15504))) (Done.add (Done.add joint16576 (Done.add joint17580 joint18529)) (Done.add (Done.add joint19435 joint20298) (Done.add joint21118 joint21919)))) (Done.add (Done.add (Done.add joint22671 (Done.add joint23410 joint24131)) (Done.add (Done.add joint24809 joint25487) (Done.add joint26158 joint26775))) (Done.add (Done.add joint27391 (Done.add joint28007 joint28623)) (Done.add (Done.add joint29184 joint29739) (Done.add joint30293 joint30848))))) (Done.add (Done.add (Done.add (Done.add joint31402 (Done.add joint31951 joint32444)) (Done.add joint32937 (Done.add joint33430 joint33923))) (Done.add (Done.add joint34416 (Done.add joint34909 joint35402)) (Done.add (Done.add joint35895 joint36326) (Done.add joint36757 joint37189)))) (Done.add (Done.add (Done.add joint37620 (Done.add joint38052 joint38483)) (Done.add (Done.add joint38914 joint39346) (Done.add joint39777 joint40208))) (Done.add (Done.add joint40640 (Done.add joint41065 joint41435)) (Done.add (Done.add joint41804 joint42174) (Done.add joint42544 joint42914)))))) (Done.add (Done.add (Done.add (Done.add (Done.add joint43283 (Done.add joint43653 joint44023)) (Done.add joint44393 (Done.add joint44762 joint45132))) (Done.add (Done.add joint45502 (Done.add joint45871 joint46241)) (Done.add (Done.add joint46611 joint46981) (Done.add joint47350 joint47720)))) (Done.add (Done.add (Done.add joint48047 (Done.add joint48355 joint48663)) (Done.add (Done.add joint48971 joint49279) (Done.add joint49587 joint49895))) (Done.add (Done.add joint50204 (Done.add joint50512 joint50820)) (Done.add (Done.add joint51128 joint51436) (Done.add joint51744 joint52052))))) (Done.add (Done.add (Done.add (Done.add joint52360 (Done.add joint52668 joint52977)) (Done.add joint53285 (Done.add joint53593 joint53901))) (Done.add (Done.add joint54209 (Done.add joint54517 joint54825)) (Done.add (Done.add joint55133 joint55442) (Done.add joint55750 joint56058)))) (Done.add (Done.add (Done.add joint56366 (Done.add joint56674 joint56982)) (Done.add (Done.add joint57290 joint57561) (Done.add joint57808 joint58054))) (Done.add (Done.add joint58301 (Done.add joint58547 joint58794)) (Done.add (Done.add joint59040 joint59287) (Done.add joint59533 joint59780)))))))

theorem all_table : Done 1 60000 9736 499 5 11148940 :=
  Done.add small_table large_table

end EPI.Tail.Middle.One
