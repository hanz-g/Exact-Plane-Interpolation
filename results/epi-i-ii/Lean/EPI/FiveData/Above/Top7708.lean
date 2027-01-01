import EPI.FiveData.Parts.Top7708K0
import EPI.FiveData.Parts.Top7708K1
import EPI.FiveData.Parts.Top7708K2
import EPI.FiveData.Parts.Top7708K3
import EPI.FiveData.Parts.Top7708K4
import EPI.UpperInputs
import EPI.WideCheck

namespace EPI.Roster.Upper
open EPI.Sextic EPI.Roster.Five
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Top7708


theorem m7708 : At 7708 := by
  have f : First 24375 7708 := by unfold First;decide +kernel
  have a : Parameters 24375 7708 214 22 416 3 12 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K0.m7708 K1.m7708 K2.m7708 K3.m7708 K4.m7708

theorem verified : Upper.Checked [7708] :=
  (Upper.Checked.cons m7708 Upper.Checked.nil)

end Top7708
end
end EPI.Roster.Upper
