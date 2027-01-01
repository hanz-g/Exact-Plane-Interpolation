import EPI.FiveData.Parts.Top7788K0
import EPI.FiveData.Parts.Top7788K1
import EPI.FiveData.Parts.Top7788K2
import EPI.FiveData.Parts.Top7788K3
import EPI.FiveData.Parts.Top7788K4
import EPI.UpperInputs
import EPI.WideCheck

namespace EPI.Roster.Upper
open EPI.Sextic EPI.Roster.Five
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Top7788


theorem m7788 : At 7788 := by
  have f : First 24628 7788 := by unfold First;decide +kernel
  have a : Parameters 24628 7788 216 24 420 4 12 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K0.m7788 K1.m7788 K2.m7788 K3.m7788 K4.m7788

theorem verified : Upper.Checked [7788] :=
  (Upper.Checked.cons m7788 Upper.Checked.nil)

end Top7788
end
end EPI.Roster.Upper
