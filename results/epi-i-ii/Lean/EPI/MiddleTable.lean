import EPI.MiddleData.G00001
import EPI.MiddleData.G03601
import EPI.MiddleData.G07201
import EPI.MiddleData.G08184
import EPI.MiddleData.G11784
import EPI.MiddleData.G15384
import EPI.MiddleData.G18984
import EPI.MiddleData.G21322
import EPI.MiddleData.G24922
import EPI.MiddleData.G28522
import EPI.MiddleData.G32122
import EPI.MiddleData.G35722
import EPI.MiddleData.G39322
import EPI.MiddleData.G42922
import EPI.MiddleData.G46522
import EPI.MiddleData.G50122
import EPI.MiddleData.G53722
import EPI.MiddleData.G57322

namespace EPI.Tail.Middle
set_option autoImplicit false
set_option maxHeartbeats 2500000

theorem small_roster : Complete 1 8184 1328 499 285 14 39 491 :=
  (Complete.join block1 (Complete.join block3601 block7201))

theorem middle_roster : Complete 8184 21322 2132 0 1967 15 0 150 :=
  (Complete.join (Complete.join block8184 block11784) (Complete.join block15384 block18984))

theorem last_roster : Complete 21322 60000 6276 0 6276 0 0 0 :=
  (Complete.join (Complete.join (Complete.join block21322 block24922) (Complete.join block28522 (Complete.join block32122 block35722))) (Complete.join (Complete.join block39322 (Complete.join block42922 block46522)) (Complete.join block50122 (Complete.join block53722 block57322))))

theorem intermediate : Complete 8184 60000 8408 0 8243 15 0 150 :=
  Complete.join middle_roster last_roster

theorem all_roster : Complete 1 60000 9736 499 8528 29 39 641 :=
  Complete.join small_roster intermediate

end EPI.Tail.Middle
