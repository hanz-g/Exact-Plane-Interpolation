import EPI.FiveData.Parts.Top6611K0
import EPI.FiveData.Parts.Top6611K1
import EPI.FiveData.Parts.Top6611K2
import EPI.FiveData.Parts.Top6611K3
import EPI.FiveData.Parts.Top6611K4
import EPI.UpperInputs
import EPI.WideCheck

namespace EPI.Roster.Upper
open EPI.Sextic EPI.Roster.Five
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Top6611


theorem m6611 : At 6611 := by
  have f : First 20906 6611 := by unfold First;decide +kernel
  have a : Parameters 20906 6611 184 24 357 2 11 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K0.m6611 K1.m6611 K2.m6611 K3.m6611 K4.m6611

theorem verified : Upper.Checked [6611] :=
  (Upper.Checked.cons m6611 Upper.Checked.nil)

end Top6611
end
end EPI.Roster.Upper
