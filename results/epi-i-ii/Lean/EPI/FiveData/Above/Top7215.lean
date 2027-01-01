import EPI.FiveData.Parts.Top7215K0
import EPI.FiveData.Parts.Top7215K1
import EPI.FiveData.Parts.Top7215K2
import EPI.FiveData.Parts.Top7215K3
import EPI.FiveData.Parts.Top7215K4
import EPI.UpperInputs
import EPI.WideCheck

namespace EPI.Roster.Upper
open EPI.Sextic EPI.Roster.Five
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Top7215


theorem m7215 : At 7215 := by
  have f : First 22816 7215 := by unfold First;decide +kernel
  have a : Parameters 22816 7215 200 22 389 4 11 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K0.m7215 K1.m7215 K2.m7215 K3.m7215 K4.m7215

theorem verified : Upper.Checked [7215] :=
  (Upper.Checked.cons m7215 Upper.Checked.nil)

end Top7215
end
end EPI.Roster.Upper
