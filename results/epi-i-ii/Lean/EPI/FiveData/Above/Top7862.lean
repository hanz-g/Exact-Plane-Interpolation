import EPI.FiveData.Parts.Top7862K0
import EPI.FiveData.Parts.Top7862K1
import EPI.FiveData.Parts.Top7862K2
import EPI.FiveData.Parts.Top7862K3
import EPI.FiveData.Parts.Top7862K4
import EPI.UpperInputs
import EPI.WideCheck

namespace EPI.Roster.Upper
open EPI.Sextic EPI.Roster.Five
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Top7862


theorem m7862 : At 7862 := by
  have f : First 24862 7862 := by unfold First;decide +kernel
  have a : Parameters 24862 7862 218 23 424 4 12 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K0.m7862 K1.m7862 K2.m7862 K3.m7862 K4.m7862

theorem verified : Upper.Checked [7862] :=
  (Upper.Checked.cons m7862 Upper.Checked.nil)

end Top7862
end
end EPI.Roster.Upper
