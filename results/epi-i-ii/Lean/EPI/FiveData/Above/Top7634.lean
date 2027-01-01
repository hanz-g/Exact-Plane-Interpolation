import EPI.FiveData.Parts.Top7634K0
import EPI.FiveData.Parts.Top7634K1
import EPI.FiveData.Parts.Top7634K2
import EPI.FiveData.Parts.Top7634K3
import EPI.FiveData.Parts.Top7634K4
import EPI.UpperInputs
import EPI.WideCheck

namespace EPI.Roster.Upper
open EPI.Sextic EPI.Roster.Five
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Top7634


theorem m7634 : At 7634 := by
  have f : First 24141 7634 := by unfold First;decide +kernel
  have a : Parameters 24141 7634 212 23 412 3 12 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K0.m7634 K1.m7634 K2.m7634 K3.m7634 K4.m7634

theorem verified : Upper.Checked [7634] :=
  (Upper.Checked.cons m7634 Upper.Checked.nil)

end Top7634
end
end EPI.Roster.Upper
