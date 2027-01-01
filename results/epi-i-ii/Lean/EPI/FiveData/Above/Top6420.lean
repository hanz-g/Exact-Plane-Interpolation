import EPI.FiveData.Parts.Top6420K0
import EPI.FiveData.Parts.Top6420K1
import EPI.FiveData.Parts.Top6420K2
import EPI.FiveData.Parts.Top6420K3
import EPI.FiveData.Parts.Top6420K4
import EPI.UpperInputs
import EPI.WideCheck

namespace EPI.Roster.Upper
open EPI.Sextic EPI.Roster.Five
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Top6420


theorem m6420 : At 6420 := by
  have f : First 20302 6420 := by unfold First;decide +kernel
  have a : Parameters 20302 6420 178 23 346 4 10 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K0.m6420 K1.m6420 K2.m6420 K3.m6420 K4.m6420

theorem verified : Upper.Checked [6420] :=
  (Upper.Checked.cons m6420 Upper.Checked.nil)

end Top6420
end
end EPI.Roster.Upper
