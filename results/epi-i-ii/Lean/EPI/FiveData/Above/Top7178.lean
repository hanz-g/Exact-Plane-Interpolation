import EPI.FiveData.Parts.Top7178K0
import EPI.FiveData.Parts.Top7178K1
import EPI.FiveData.Parts.Top7178K2
import EPI.FiveData.Parts.Top7178K3
import EPI.FiveData.Parts.Top7178K4
import EPI.UpperInputs
import EPI.WideCheck

namespace EPI.Roster.Upper
open EPI.Sextic EPI.Roster.Five
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Top7178


theorem m7178 : At 7178 := by
  have f : First 22699 7178 := by unfold First;decide +kernel
  have a : Parameters 22699 7178 200 23 388 1 12 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K0.m7178 K1.m7178 K2.m7178 K3.m7178 K4.m7178

theorem verified : Upper.Checked [7178] :=
  (Upper.Checked.cons m7178 Upper.Checked.nil)

end Top7178
end
end EPI.Roster.Upper
