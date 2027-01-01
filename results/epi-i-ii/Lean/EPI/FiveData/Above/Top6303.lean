import EPI.FiveData.Parts.Top6303K0
import EPI.FiveData.Parts.Top6303K1
import EPI.FiveData.Parts.Top6303K2
import EPI.FiveData.Parts.Top6303K3
import EPI.FiveData.Parts.Top6303K4
import EPI.UpperInputs
import EPI.WideCheck

namespace EPI.Roster.Upper
open EPI.Sextic EPI.Roster.Five
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Top6303


theorem m6303 : At 6303 := by
  have f : First 19932 6303 := by unfold First;decide +kernel
  have a : Parameters 19932 6303 176 22 341 0 11 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K0.m6303 K1.m6303 K2.m6303 K3.m6303 K4.m6303

theorem verified : Upper.Checked [6303] :=
  (Upper.Checked.cons m6303 Upper.Checked.nil)

end Top6303
end
end EPI.Roster.Upper
