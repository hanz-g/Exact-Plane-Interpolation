import EPI.FiveData.Parts.Top7104K0
import EPI.FiveData.Parts.Top7104K1
import EPI.FiveData.Parts.Top7104K2
import EPI.FiveData.Parts.Top7104K3
import EPI.FiveData.Parts.Top7104K4
import EPI.UpperInputs
import EPI.WideCheck

namespace EPI.Roster.Upper
open EPI.Sextic EPI.Roster.Five
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Top7104


theorem m7104 : At 7104 := by
  have f : First 22465 7104 := by unfold First;decide +kernel
  have a : Parameters 22465 7104 198 24 384 1 12 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K0.m7104 K1.m7104 K2.m7104 K3.m7104 K4.m7104

theorem verified : Upper.Checked [7104] :=
  (Upper.Checked.cons m7104 Upper.Checked.nil)

end Top7104
end
end EPI.Roster.Upper
