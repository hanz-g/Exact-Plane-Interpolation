import EPI.FiveData.Parts.Top8127K0
import EPI.FiveData.Parts.Top8127K1
import EPI.FiveData.Parts.Top8127K2
import EPI.FiveData.Parts.Top8127K3
import EPI.FiveData.Parts.Top8127K4
import EPI.UpperInputs
import EPI.WideCheck

namespace EPI.Roster.Upper
open EPI.Sextic EPI.Roster.Five
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Top8127


theorem m8127 : At 8127 := by
  have f : First 25700 8127 := by unfold First;decide +kernel
  have a : Parameters 25700 8127 226 23 439 2 13 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K0.m8127 K1.m8127 K2.m8127 K3.m8127 K4.m8127

theorem verified : Upper.Checked [8127] :=
  (Upper.Checked.cons m8127 Upper.Checked.nil)

end Top8127
end
end EPI.Roster.Upper
