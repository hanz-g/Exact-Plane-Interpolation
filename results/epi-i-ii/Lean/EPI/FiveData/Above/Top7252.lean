import EPI.FiveData.Parts.Top7252K0
import EPI.FiveData.Parts.Top7252K1
import EPI.FiveData.Parts.Top7252K2
import EPI.FiveData.Parts.Top7252K3
import EPI.FiveData.Parts.Top7252K4
import EPI.UpperInputs
import EPI.WideCheck

namespace EPI.Roster.Upper
open EPI.Sextic EPI.Roster.Five
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Top7252


theorem m7252 : At 7252 := by
  have f : First 22933 7252 := by unfold First;decide +kernel
  have a : Parameters 22933 7252 202 22 392 1 12 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K0.m7252 K1.m7252 K2.m7252 K3.m7252 K4.m7252

theorem verified : Upper.Checked [7252] :=
  (Upper.Checked.cons m7252 Upper.Checked.nil)

end Top7252
end
end EPI.Roster.Upper
