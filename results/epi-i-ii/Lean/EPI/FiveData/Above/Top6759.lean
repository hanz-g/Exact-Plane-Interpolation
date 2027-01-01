import EPI.FiveData.Parts.Top6759K0
import EPI.FiveData.Parts.Top6759K1
import EPI.FiveData.Parts.Top6759K2
import EPI.FiveData.Parts.Top6759K3
import EPI.FiveData.Parts.Top6759K4
import EPI.UpperInputs
import EPI.WideCheck

namespace EPI.Roster.Upper
open EPI.Sextic EPI.Roster.Five
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Top6759


theorem m6759 : At 6759 := by
  have f : First 21374 6759 := by unfold First;decide +kernel
  have a : Parameters 21374 6759 188 22 365 2 11 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K0.m6759 K1.m6759 K2.m6759 K3.m6759 K4.m6759

theorem verified : Upper.Checked [6759] :=
  (Upper.Checked.cons m6759 Upper.Checked.nil)

end Top6759
end
end EPI.Roster.Upper
