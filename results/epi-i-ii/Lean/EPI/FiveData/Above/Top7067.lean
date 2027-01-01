import EPI.FiveData.Parts.Top7067K0
import EPI.FiveData.Parts.Top7067K1
import EPI.FiveData.Parts.Top7067K2
import EPI.FiveData.Parts.Top7067K3
import EPI.FiveData.Parts.Top7067K4
import EPI.UpperInputs
import EPI.WideCheck

namespace EPI.Roster.Upper
open EPI.Sextic EPI.Roster.Five
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Top7067


theorem m7067 : At 7067 := by
  have f : First 22348 7067 := by unfold First;decide +kernel
  have a : Parameters 22348 7067 196 24 381 4 11 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K0.m7067 K1.m7067 K2.m7067 K3.m7067 K4.m7067

theorem verified : Upper.Checked [7067] :=
  (Upper.Checked.cons m7067 Upper.Checked.nil)

end Top7067
end
end EPI.Roster.Upper
