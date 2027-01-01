import EPI.FiveData.Parts.Top7332K0
import EPI.FiveData.Parts.Top7332K1
import EPI.FiveData.Parts.Top7332K2
import EPI.FiveData.Parts.Top7332K3
import EPI.FiveData.Parts.Top7332K4
import EPI.UpperInputs
import EPI.WideCheck

namespace EPI.Roster.Upper
open EPI.Sextic EPI.Roster.Five
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Top7332


theorem m7332 : At 7332 := by
  have f : First 23186 7332 := by unfold First;decide +kernel
  have a : Parameters 23186 7332 204 24 396 2 12 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K0.m7332 K1.m7332 K2.m7332 K3.m7332 K4.m7332

theorem verified : Upper.Checked [7332] :=
  (Upper.Checked.cons m7332 Upper.Checked.nil)

end Top7332
end
end EPI.Roster.Upper
