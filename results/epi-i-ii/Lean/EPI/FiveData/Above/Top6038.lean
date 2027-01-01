import EPI.FiveData.Parts.Top6038K0
import EPI.FiveData.Parts.Top6038K1
import EPI.FiveData.Parts.Top6038K2
import EPI.FiveData.Parts.Top6038K3
import EPI.FiveData.Parts.Top6038K4
import EPI.UpperInputs
import EPI.WideCheck

namespace EPI.Roster.Upper
open EPI.Sextic EPI.Roster.Five
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Top6038


theorem m6038 : At 6038 := by
  have f : First 19094 6038 := by unfold First;decide +kernel
  have a : Parameters 19094 6038 168 22 326 2 10 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K0.m6038 K1.m6038 K2.m6038 K3.m6038 K4.m6038

theorem verified : Upper.Checked [6038] :=
  (Upper.Checked.cons m6038 Upper.Checked.nil)

end Top6038
end
end EPI.Roster.Upper
