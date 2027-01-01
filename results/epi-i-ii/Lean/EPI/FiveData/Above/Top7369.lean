import EPI.FiveData.Parts.Top7369K0
import EPI.FiveData.Parts.Top7369K1
import EPI.FiveData.Parts.Top7369K2
import EPI.FiveData.Parts.Top7369K3
import EPI.FiveData.Parts.Top7369K4
import EPI.UpperInputs
import EPI.WideCheck

namespace EPI.Roster.Upper
open EPI.Sextic EPI.Roster.Five
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Top7369


theorem m7369 : At 7369 := by
  have f : First 23303 7369 := by unfold First;decide +kernel
  have a : Parameters 23303 7369 204 23 397 5 11 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K0.m7369 K1.m7369 K2.m7369 K3.m7369 K4.m7369

theorem verified : Upper.Checked [7369] :=
  (Upper.Checked.cons m7369 Upper.Checked.nil)

end Top7369
end
end EPI.Roster.Upper
