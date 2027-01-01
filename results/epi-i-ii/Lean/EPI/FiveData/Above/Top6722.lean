import EPI.FiveData.Parts.Top6722K0
import EPI.FiveData.Parts.Top6722K1
import EPI.FiveData.Parts.Top6722K2
import EPI.FiveData.Parts.Top6722K3
import EPI.FiveData.Parts.Top6722K4
import EPI.UpperInputs
import EPI.WideCheck

namespace EPI.Roster.Upper
open EPI.Sextic EPI.Roster.Five
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Top6722


theorem m6722 : At 6722 := by
  have f : First 21257 6722 := by unfold First;decide +kernel
  have a : Parameters 21257 6722 186 22 362 5 10 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K0.m6722 K1.m6722 K2.m6722 K3.m6722 K4.m6722

theorem verified : Upper.Checked [6722] :=
  (Upper.Checked.cons m6722 Upper.Checked.nil)

end Top6722
end
end EPI.Roster.Upper
