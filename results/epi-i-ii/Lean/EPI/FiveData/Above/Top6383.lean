import EPI.FiveData.Parts.Top6383K0
import EPI.FiveData.Parts.Top6383K1
import EPI.FiveData.Parts.Top6383K2
import EPI.FiveData.Parts.Top6383K3
import EPI.FiveData.Parts.Top6383K4
import EPI.UpperInputs
import EPI.WideCheck

namespace EPI.Roster.Upper
open EPI.Sextic EPI.Roster.Five
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Top6383


theorem m6383 : At 6383 := by
  have f : First 20185 6383 := by unfold First;decide +kernel
  have a : Parameters 20185 6383 178 24 345 1 11 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K0.m6383 K1.m6383 K2.m6383 K3.m6383 K4.m6383

theorem verified : Upper.Checked [6383] :=
  (Upper.Checked.cons m6383 Upper.Checked.nil)

end Top6383
end
end EPI.Roster.Upper
