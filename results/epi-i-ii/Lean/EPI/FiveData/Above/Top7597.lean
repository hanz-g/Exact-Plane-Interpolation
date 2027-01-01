import EPI.FiveData.Parts.Top7597K0
import EPI.FiveData.Parts.Top7597K1
import EPI.FiveData.Parts.Top7597K2
import EPI.FiveData.Parts.Top7597K3
import EPI.FiveData.Parts.Top7597K4
import EPI.UpperInputs
import EPI.WideCheck

namespace EPI.Roster.Upper
open EPI.Sextic EPI.Roster.Five
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Top7597


theorem m7597 : At 7597 := by
  have f : First 24024 7597 := by unfold First;decide +kernel
  have a : Parameters 24024 7597 212 24 411 0 13 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K0.m7597 K1.m7597 K2.m7597 K3.m7597 K4.m7597

theorem verified : Upper.Checked [7597] :=
  (Upper.Checked.cons m7597 Upper.Checked.nil)

end Top7597
end
end EPI.Roster.Upper
