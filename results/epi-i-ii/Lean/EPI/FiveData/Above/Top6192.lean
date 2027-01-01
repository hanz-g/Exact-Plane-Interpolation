import EPI.FiveData.Parts.Top6192K0
import EPI.FiveData.Parts.Top6192K1
import EPI.FiveData.Parts.Top6192K2
import EPI.FiveData.Parts.Top6192K3
import EPI.FiveData.Parts.Top6192K4
import EPI.UpperInputs
import EPI.WideCheck

namespace EPI.Roster.Upper
open EPI.Sextic EPI.Roster.Five
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Top6192


theorem m6192 : At 6192 := by
  have f : First 19581 6192 := by unfold First;decide +kernel
  have a : Parameters 19581 6192 172 23 334 3 10 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K0.m6192 K1.m6192 K2.m6192 K3.m6192 K4.m6192

theorem verified : Upper.Checked [6192] :=
  (Upper.Checked.cons m6192 Upper.Checked.nil)

end Top6192
end
end EPI.Roster.Upper
