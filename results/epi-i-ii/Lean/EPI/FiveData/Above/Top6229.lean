import EPI.FiveData.Parts.Top6229K0
import EPI.FiveData.Parts.Top6229K1
import EPI.FiveData.Parts.Top6229K2
import EPI.FiveData.Parts.Top6229K3
import EPI.FiveData.Parts.Top6229K4
import EPI.UpperInputs
import EPI.WideCheck

namespace EPI.Roster.Upper
open EPI.Sextic EPI.Roster.Five
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Top6229


theorem m6229 : At 6229 := by
  have f : First 19698 6229 := by unfold First;decide +kernel
  have a : Parameters 19698 6229 174 23 337 0 11 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K0.m6229 K1.m6229 K2.m6229 K3.m6229 K4.m6229

theorem verified : Upper.Checked [6229] :=
  (Upper.Checked.cons m6229 Upper.Checked.nil)

end Top6229
end
end EPI.Roster.Upper
