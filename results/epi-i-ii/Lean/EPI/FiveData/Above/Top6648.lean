import EPI.FiveData.Parts.Top6648K0
import EPI.FiveData.Parts.Top6648K1
import EPI.FiveData.Parts.Top6648K2
import EPI.FiveData.Parts.Top6648K3
import EPI.FiveData.Parts.Top6648K4
import EPI.UpperInputs
import EPI.WideCheck

namespace EPI.Roster.Upper
open EPI.Sextic EPI.Roster.Five
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Top6648


theorem m6648 : At 6648 := by
  have f : First 21023 6648 := by unfold First;decide +kernel
  have a : Parameters 21023 6648 184 23 358 5 10 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K0.m6648 K1.m6648 K2.m6648 K3.m6648 K4.m6648

theorem verified : Upper.Checked [6648] :=
  (Upper.Checked.cons m6648 Upper.Checked.nil)

end Top6648
end
end EPI.Roster.Upper
