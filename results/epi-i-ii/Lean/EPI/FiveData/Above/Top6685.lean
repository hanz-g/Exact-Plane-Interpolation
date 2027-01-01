import EPI.FiveData.Parts.Top6685K0
import EPI.FiveData.Parts.Top6685K1
import EPI.FiveData.Parts.Top6685K2
import EPI.FiveData.Parts.Top6685K3
import EPI.FiveData.Parts.Top6685K4
import EPI.UpperInputs
import EPI.WideCheck

namespace EPI.Roster.Upper
open EPI.Sextic EPI.Roster.Five
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Top6685


theorem m6685 : At 6685 := by
  have f : First 21140 6685 := by unfold First;decide +kernel
  have a : Parameters 21140 6685 186 23 361 2 11 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K0.m6685 K1.m6685 K2.m6685 K3.m6685 K4.m6685

theorem verified : Upper.Checked [6685] :=
  (Upper.Checked.cons m6685 Upper.Checked.nil)

end Top6685
end
end EPI.Roster.Upper
