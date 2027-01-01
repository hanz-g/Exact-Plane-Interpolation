import EPI.FiveData.Parts.Top7295K0
import EPI.FiveData.Parts.Top7295K1
import EPI.FiveData.Parts.Top7295K2
import EPI.FiveData.Parts.Top7295K3
import EPI.FiveData.Parts.Top7295K4
import EPI.UpperInputs
import EPI.WideCheck

namespace EPI.Roster.Upper
open EPI.Sextic EPI.Roster.Five
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Top7295


theorem m7295 : At 7295 := by
  have f : First 23069 7295 := by unfold First;decide +kernel
  have a : Parameters 23069 7295 202 24 393 5 11 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K0.m7295 K1.m7295 K2.m7295 K3.m7295 K4.m7295

theorem verified : Upper.Checked [7295] :=
  (Upper.Checked.cons m7295 Upper.Checked.nil)

end Top7295
end
end EPI.Roster.Upper
