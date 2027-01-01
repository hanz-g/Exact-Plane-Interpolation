import EPI.FiveData.Parts.Top6987K0
import EPI.FiveData.Parts.Top6987K1
import EPI.FiveData.Parts.Top6987K2
import EPI.FiveData.Parts.Top6987K3
import EPI.FiveData.Parts.Top6987K4
import EPI.UpperInputs
import EPI.WideCheck

namespace EPI.Roster.Upper
open EPI.Sextic EPI.Roster.Five
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Top6987


theorem m6987 : At 6987 := by
  have f : First 22095 6987 := by unfold First;decide +kernel
  have a : Parameters 22095 6987 194 22 377 3 11 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K0.m6987 K1.m6987 K2.m6987 K3.m6987 K4.m6987

theorem verified : Upper.Checked [6987] :=
  (Upper.Checked.cons m6987 Upper.Checked.nil)

end Top6987
end
end EPI.Roster.Upper
