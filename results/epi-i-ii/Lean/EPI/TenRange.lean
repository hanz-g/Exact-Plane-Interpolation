import EPI.TenExt
import EPI.OrbitData.M13
import EPI.OrbitData.M14
import EPI.OrbitData.M15
import EPI.OrbitData.M16
import EPI.OrbitData.M17
import EPI.OrbitData.M18
import EPI.OrbitData.M19
import EPI.OrbitData.M20
import EPI.OrbitData.M21
import EPI.OrbitData.M22
import EPI.OrbitData.M23
import EPI.OrbitData.M24
import EPI.OrbitData.M25

namespace EPI.Ten
open BiranII
set_option autoImplicit false
local instance : Fact (Nat.Prime 41) := ⟨by decide⟩

theorem through13 : Verified 13 := start.add OrbitData.M13.all_degrees
theorem through14 : Verified 14 := through13.add OrbitData.M14.all_degrees
theorem through15 : Verified 15 := through14.add OrbitData.M15.all_degrees
theorem through16 : Verified 16 := through15.add OrbitData.M16.all_degrees
theorem through17 : Verified 17 := through16.add OrbitData.M17.all_degrees
theorem through18 : Verified 18 := through17.add OrbitData.M18.all_degrees
theorem through19 : Verified 19 := through18.add OrbitData.M19.all_degrees
theorem through20 : Verified 20 := through19.add OrbitData.M20.all_degrees
theorem through21 : Verified 21 := through20.add OrbitData.M21.all_degrees
theorem through22 : Verified 22 := through21.add OrbitData.M22.all_degrees
theorem through23 : Verified 23 := through22.add OrbitData.M23.all_degrees
theorem through24 : Verified 24 := through23.add OrbitData.M24.all_degrees
theorem through25 : Verified 25 := through24.add OrbitData.M25.all_degrees

theorem certified : Verified 25 := through25

end EPI.Ten
