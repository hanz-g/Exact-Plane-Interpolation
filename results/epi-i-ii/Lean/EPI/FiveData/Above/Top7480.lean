import EPI.FiveData.Parts.Top7480K0
import EPI.FiveData.Parts.Top7480K1
import EPI.FiveData.Parts.Top7480K2
import EPI.FiveData.Parts.Top7480K3
import EPI.FiveData.Parts.Top7480K4
import EPI.UpperInputs
import EPI.WideCheck

namespace EPI.Roster.Upper
open EPI.Sextic EPI.Roster.Five
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Top7480


theorem m7480 : At 7480 := by
  have f : First 23654 7480 := by unfold First;decide +kernel
  have a : Parameters 23654 7480 208 22 404 2 12 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K0.m7480 K1.m7480 K2.m7480 K3.m7480 K4.m7480

theorem verified : Upper.Checked [7480] :=
  (Upper.Checked.cons m7480 Upper.Checked.nil)

end Top7480
end
end EPI.Roster.Upper
