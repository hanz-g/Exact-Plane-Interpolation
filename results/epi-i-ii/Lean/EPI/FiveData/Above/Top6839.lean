import EPI.FiveData.Parts.Top6839K0
import EPI.FiveData.Parts.Top6839K1
import EPI.FiveData.Parts.Top6839K2
import EPI.FiveData.Parts.Top6839K3
import EPI.FiveData.Parts.Top6839K4
import EPI.UpperInputs
import EPI.WideCheck

namespace EPI.Roster.Upper
open EPI.Sextic EPI.Roster.Five
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Top6839


theorem m6839 : At 6839 := by
  have f : First 21627 6839 := by unfold First;decide +kernel
  have a : Parameters 21627 6839 190 24 369 3 11 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K0.m6839 K1.m6839 K2.m6839 K3.m6839 K4.m6839

theorem verified : Upper.Checked [6839] :=
  (Upper.Checked.cons m6839 Upper.Checked.nil)

end Top6839
end
end EPI.Roster.Upper
