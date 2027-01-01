import EPI.FiveData.Parts.Top6001K0
import EPI.FiveData.Parts.Top6001K1
import EPI.FiveData.Parts.Top6001K2
import EPI.FiveData.Parts.Top6001K3
import EPI.FiveData.Parts.Top6001K4
import EPI.UpperInputs
import EPI.WideCheck

namespace EPI.Roster.Upper
open EPI.Sextic EPI.Roster.Five
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Top6001


theorem m6001 : At 6001 := by
  have f : First 18977 6001 := by unfold First;decide +kernel
  have a : Parameters 18977 6001 166 22 323 5 9 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K0.m6001 K1.m6001 K2.m6001 K3.m6001 K4.m6001

theorem verified : Upper.Checked [6001] :=
  (Upper.Checked.cons m6001 Upper.Checked.nil)

end Top6001
end
end EPI.Roster.Upper
