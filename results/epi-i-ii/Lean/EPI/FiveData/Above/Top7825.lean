import EPI.FiveData.Parts.Top7825K0
import EPI.FiveData.Parts.Top7825K1
import EPI.FiveData.Parts.Top7825K2
import EPI.FiveData.Parts.Top7825K3
import EPI.FiveData.Parts.Top7825K4
import EPI.UpperInputs
import EPI.WideCheck

namespace EPI.Roster.Upper
open EPI.Sextic EPI.Roster.Five
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Top7825


theorem m7825 : At 7825 := by
  have f : First 24745 7825 := by unfold First;decide +kernel
  have a : Parameters 24745 7825 218 24 423 1 13 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K0.m7825 K1.m7825 K2.m7825 K3.m7825 K4.m7825

theorem verified : Upper.Checked [7825] :=
  (Upper.Checked.cons m7825 Upper.Checked.nil)

end Top7825
end
end EPI.Roster.Upper
