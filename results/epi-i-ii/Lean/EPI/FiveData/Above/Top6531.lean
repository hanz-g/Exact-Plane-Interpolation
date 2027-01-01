import EPI.FiveData.Parts.Top6531K0
import EPI.FiveData.Parts.Top6531K1
import EPI.FiveData.Parts.Top6531K2
import EPI.FiveData.Parts.Top6531K3
import EPI.FiveData.Parts.Top6531K4
import EPI.UpperInputs
import EPI.WideCheck

namespace EPI.Roster.Upper
open EPI.Sextic EPI.Roster.Five
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Top6531


theorem m6531 : At 6531 := by
  have f : First 20653 6531 := by unfold First;decide +kernel
  have a : Parameters 20653 6531 182 22 353 1 11 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K0.m6531 K1.m6531 K2.m6531 K3.m6531 K4.m6531

theorem verified : Upper.Checked [6531] :=
  (Upper.Checked.cons m6531 Upper.Checked.nil)

end Top6531
end
end EPI.Roster.Upper
