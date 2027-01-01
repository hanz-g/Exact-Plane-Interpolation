import EPI.FiveData.Parts.Top6155K0
import EPI.FiveData.Parts.Top6155K1
import EPI.FiveData.Parts.Top6155K2
import EPI.FiveData.Parts.Top6155K3
import EPI.FiveData.Parts.Top6155K4
import EPI.UpperInputs
import EPI.WideCheck

namespace EPI.Roster.Upper
open EPI.Sextic EPI.Roster.Five
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Top6155


theorem m6155 : At 6155 := by
  have f : First 19464 6155 := by unfold First;decide +kernel
  have a : Parameters 19464 6155 172 24 333 0 11 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K0.m6155 K1.m6155 K2.m6155 K3.m6155 K4.m6155

theorem verified : Upper.Checked [6155] :=
  (Upper.Checked.cons m6155 Upper.Checked.nil)

end Top6155
end
end EPI.Roster.Upper
