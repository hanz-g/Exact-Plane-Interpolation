import EPI.FiveData.Parts.Top6266K0
import EPI.FiveData.Parts.Top6266K1
import EPI.FiveData.Parts.Top6266K2
import EPI.FiveData.Parts.Top6266K3
import EPI.FiveData.Parts.Top6266K4
import EPI.UpperInputs
import EPI.WideCheck

namespace EPI.Roster.Upper
open EPI.Sextic EPI.Roster.Five
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Top6266


theorem m6266 : At 6266 := by
  have f : First 19815 6266 := by unfold First;decide +kernel
  have a : Parameters 19815 6266 174 22 338 3 10 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K0.m6266 K1.m6266 K2.m6266 K3.m6266 K4.m6266

theorem verified : Upper.Checked [6266] :=
  (Upper.Checked.cons m6266 Upper.Checked.nil)

end Top6266
end
end EPI.Roster.Upper
