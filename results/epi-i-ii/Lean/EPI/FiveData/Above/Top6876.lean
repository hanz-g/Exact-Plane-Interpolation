import EPI.FiveData.Parts.Top6876K0
import EPI.FiveData.Parts.Top6876K1
import EPI.FiveData.Parts.Top6876K2
import EPI.FiveData.Parts.Top6876K3
import EPI.FiveData.Parts.Top6876K4
import EPI.UpperInputs
import EPI.WideCheck

namespace EPI.Roster.Upper
open EPI.Sextic EPI.Roster.Five
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Top6876


theorem m6876 : At 6876 := by
  have f : First 21744 6876 := by unfold First;decide +kernel
  have a : Parameters 21744 6876 192 24 372 0 12 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K0.m6876 K1.m6876 K2.m6876 K3.m6876 K4.m6876

theorem verified : Upper.Checked [6876] :=
  (Upper.Checked.cons m6876 Upper.Checked.nil)

end Top6876
end
end EPI.Roster.Upper
