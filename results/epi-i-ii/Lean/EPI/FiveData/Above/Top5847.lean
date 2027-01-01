import EPI.FiveData.Parts.Top5847K0
import EPI.FiveData.Parts.Top5847K1
import EPI.FiveData.Parts.Top5847K2
import EPI.FiveData.Parts.Top5847K3
import EPI.FiveData.Parts.Top5847K4
import EPI.UpperInputs
import EPI.WideCheck

namespace EPI.Roster.Upper
open EPI.Sextic EPI.Roster.Five
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Top5847


theorem m5847 : At 5847 := by
  have f : First 18490 5847 := by unfold First;decide +kernel
  have a : Parameters 18490 5847 162 21 315 4 9 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K0.m5847 K1.m5847 K2.m5847 K3.m5847 K4.m5847

theorem verified : Upper.Checked [5847] :=
  (Upper.Checked.cons m5847 Upper.Checked.nil)

end Top5847
end
end EPI.Roster.Upper
