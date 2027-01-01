import EPI.FiveData.Parts.Top7141K0
import EPI.FiveData.Parts.Top7141K1
import EPI.FiveData.Parts.Top7141K2
import EPI.FiveData.Parts.Top7141K3
import EPI.FiveData.Parts.Top7141K4
import EPI.UpperInputs
import EPI.WideCheck

namespace EPI.Roster.Upper
open EPI.Sextic EPI.Roster.Five
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Top7141


theorem m7141 : At 7141 := by
  have f : First 22582 7141 := by unfold First;decide +kernel
  have a : Parameters 22582 7141 198 23 385 4 11 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K0.m7141 K1.m7141 K2.m7141 K3.m7141 K4.m7141

theorem verified : Upper.Checked [7141] :=
  (Upper.Checked.cons m7141 Upper.Checked.nil)

end Top7141
end
end EPI.Roster.Upper
