import EPI.FiveData.Parts.Top7406K0
import EPI.FiveData.Parts.Top7406K1
import EPI.FiveData.Parts.Top7406K2
import EPI.FiveData.Parts.Top7406K3
import EPI.FiveData.Parts.Top7406K4
import EPI.UpperInputs
import EPI.WideCheck

namespace EPI.Roster.Upper
open EPI.Sextic EPI.Roster.Five
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Top7406


theorem m7406 : At 7406 := by
  have f : First 23420 7406 := by unfold First;decide +kernel
  have a : Parameters 23420 7406 206 23 400 2 12 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K0.m7406 K1.m7406 K2.m7406 K3.m7406 K4.m7406

theorem verified : Upper.Checked [7406] :=
  (Upper.Checked.cons m7406 Upper.Checked.nil)

end Top7406
end
end EPI.Roster.Upper
