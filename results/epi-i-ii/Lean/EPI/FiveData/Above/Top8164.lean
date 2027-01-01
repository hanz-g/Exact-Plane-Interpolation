import EPI.FiveData.Parts.Top8164K0
import EPI.FiveData.Parts.Top8164K1
import EPI.FiveData.Parts.Top8164K2
import EPI.FiveData.Parts.Top8164K3
import EPI.FiveData.Parts.Top8164K4
import EPI.UpperInputs
import EPI.WideCheck

namespace EPI.Roster.Upper
open EPI.Sextic EPI.Roster.Five
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Top8164


theorem m8164 : At 8164 := by
  have f : First 25817 8164 := by unfold First;decide +kernel
  have a : Parameters 25817 8164 226 22 440 5 12 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K0.m8164 K1.m8164 K2.m8164 K3.m8164 K4.m8164

theorem verified : Upper.Checked [8164] :=
  (Upper.Checked.cons m8164 Upper.Checked.nil)

end Top8164
end
end EPI.Roster.Upper
