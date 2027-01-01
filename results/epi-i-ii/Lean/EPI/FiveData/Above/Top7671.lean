import EPI.FiveData.Parts.Top7671K0
import EPI.FiveData.Parts.Top7671K1
import EPI.FiveData.Parts.Top7671K2
import EPI.FiveData.Parts.Top7671K3
import EPI.FiveData.Parts.Top7671K4
import EPI.UpperInputs
import EPI.WideCheck

namespace EPI.Roster.Upper
open EPI.Sextic EPI.Roster.Five
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Top7671


theorem m7671 : At 7671 := by
  have f : First 24258 7671 := by unfold First;decide +kernel
  have a : Parameters 24258 7671 214 23 415 0 13 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K0.m7671 K1.m7671 K2.m7671 K3.m7671 K4.m7671

theorem verified : Upper.Checked [7671] :=
  (Upper.Checked.cons m7671 Upper.Checked.nil)

end Top7671
end
end EPI.Roster.Upper
