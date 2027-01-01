import EPI.FiveData.Parts.Top6075K0
import EPI.FiveData.Parts.Top6075K1
import EPI.FiveData.Parts.Top6075K2
import EPI.FiveData.Parts.Top6075K3
import EPI.FiveData.Parts.Top6075K4
import EPI.UpperInputs
import EPI.WideCheck

namespace EPI.Roster.Upper
open EPI.Sextic EPI.Roster.Five
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Top6075


theorem m6075 : At 6075 := by
  have f : First 19211 6075 := by unfold First;decide +kernel
  have a : Parameters 19211 6075 168 21 327 5 9 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K0.m6075 K1.m6075 K2.m6075 K3.m6075 K4.m6075

theorem verified : Upper.Checked [6075] :=
  (Upper.Checked.cons m6075 Upper.Checked.nil)

end Top6075
end
end EPI.Roster.Upper
