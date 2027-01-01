import EPI.FiveData.Parts.Top6913K0
import EPI.FiveData.Parts.Top6913K1
import EPI.FiveData.Parts.Top6913K2
import EPI.FiveData.Parts.Top6913K3
import EPI.FiveData.Parts.Top6913K4
import EPI.UpperInputs
import EPI.WideCheck

namespace EPI.Roster.Upper
open EPI.Sextic EPI.Roster.Five
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Top6913


theorem m6913 : At 6913 := by
  have f : First 21861 6913 := by unfold First;decide +kernel
  have a : Parameters 21861 6913 192 23 373 3 11 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K0.m6913 K1.m6913 K2.m6913 K3.m6913 K4.m6913

theorem verified : Upper.Checked [6913] :=
  (Upper.Checked.cons m6913 Upper.Checked.nil)

end Top6913
end
end EPI.Roster.Upper
