import EPI.FiveData.Parts.Top6494K0
import EPI.FiveData.Parts.Top6494K1
import EPI.FiveData.Parts.Top6494K2
import EPI.FiveData.Parts.Top6494K3
import EPI.FiveData.Parts.Top6494K4
import EPI.UpperInputs
import EPI.WideCheck

namespace EPI.Roster.Upper
open EPI.Sextic EPI.Roster.Five
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Top6494


theorem m6494 : At 6494 := by
  have f : First 20536 6494 := by unfold First;decide +kernel
  have a : Parameters 20536 6494 180 22 350 4 10 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K0.m6494 K1.m6494 K2.m6494 K3.m6494 K4.m6494

theorem verified : Upper.Checked [6494] :=
  (Upper.Checked.cons m6494 Upper.Checked.nil)

end Top6494
end
end EPI.Roster.Upper
