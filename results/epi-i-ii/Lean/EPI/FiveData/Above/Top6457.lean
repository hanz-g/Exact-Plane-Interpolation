import EPI.FiveData.Parts.Top6457K0
import EPI.FiveData.Parts.Top6457K1
import EPI.FiveData.Parts.Top6457K2
import EPI.FiveData.Parts.Top6457K3
import EPI.FiveData.Parts.Top6457K4
import EPI.UpperInputs
import EPI.WideCheck

namespace EPI.Roster.Upper
open EPI.Sextic EPI.Roster.Five
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Top6457


theorem m6457 : At 6457 := by
  have f : First 20419 6457 := by unfold First;decide +kernel
  have a : Parameters 20419 6457 180 23 349 1 11 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K0.m6457 K1.m6457 K2.m6457 K3.m6457 K4.m6457

theorem verified : Upper.Checked [6457] :=
  (Upper.Checked.cons m6457 Upper.Checked.nil)

end Top6457
end
end EPI.Roster.Upper
