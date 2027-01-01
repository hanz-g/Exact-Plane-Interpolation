import EPI.FiveData.Parts.Top5964K0
import EPI.FiveData.Parts.Top5964K1
import EPI.FiveData.Parts.Top5964K2
import EPI.FiveData.Parts.Top5964K3
import EPI.FiveData.Parts.Top5964K4
import EPI.UpperInputs
import EPI.WideCheck

namespace EPI.Roster.Upper
open EPI.Sextic EPI.Roster.Five
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Top5964


theorem m5964 : At 5964 := by
  have f : First 18860 5964 := by unfold First;decide +kernel
  have a : Parameters 18860 5964 166 23 322 2 10 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K0.m5964 K1.m5964 K2.m5964 K3.m5964 K4.m5964

theorem verified : Upper.Checked [5964] :=
  (Upper.Checked.cons m5964 Upper.Checked.nil)

end Top5964
end
end EPI.Roster.Upper
