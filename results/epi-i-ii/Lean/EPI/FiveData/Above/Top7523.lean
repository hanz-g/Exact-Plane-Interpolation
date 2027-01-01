import EPI.FiveData.Parts.Top7523K0
import EPI.FiveData.Parts.Top7523K1
import EPI.FiveData.Parts.Top7523K2
import EPI.FiveData.Parts.Top7523K3
import EPI.FiveData.Parts.Top7523K4
import EPI.UpperInputs
import EPI.WideCheck

namespace EPI.Roster.Upper
open EPI.Sextic EPI.Roster.Five
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Top7523


theorem m7523 : At 7523 := by
  have f : First 23790 7523 := by unfold First;decide +kernel
  have a : Parameters 23790 7523 210 25 407 0 13 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K0.m7523 K1.m7523 K2.m7523 K3.m7523 K4.m7523

theorem verified : Upper.Checked [7523] :=
  (Upper.Checked.cons m7523 Upper.Checked.nil)

end Top7523
end
end EPI.Roster.Upper
