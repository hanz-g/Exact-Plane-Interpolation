import EPI.FiveData.Parts.Top8016K0
import EPI.FiveData.Parts.Top8016K1
import EPI.FiveData.Parts.Top8016K2
import EPI.FiveData.Parts.Top8016K3
import EPI.FiveData.Parts.Top8016K4
import EPI.UpperInputs
import EPI.WideCheck

namespace EPI.Roster.Upper
open EPI.Sextic EPI.Roster.Five
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Top8016


theorem m8016 : At 8016 := by
  have f : First 25349 8016 := by unfold First;decide +kernel
  have a : Parameters 25349 8016 222 24 432 5 12 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K0.m8016 K1.m8016 K2.m8016 K3.m8016 K4.m8016

theorem verified : Upper.Checked [8016] :=
  (Upper.Checked.cons m8016 Upper.Checked.nil)

end Top8016
end
end EPI.Roster.Upper
