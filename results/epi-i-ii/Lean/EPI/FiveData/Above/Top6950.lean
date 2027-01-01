import EPI.FiveData.Parts.Top6950K0
import EPI.FiveData.Parts.Top6950K1
import EPI.FiveData.Parts.Top6950K2
import EPI.FiveData.Parts.Top6950K3
import EPI.FiveData.Parts.Top6950K4
import EPI.UpperInputs
import EPI.WideCheck

namespace EPI.Roster.Upper
open EPI.Sextic EPI.Roster.Five
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Top6950


theorem m6950 : At 6950 := by
  have f : First 21978 6950 := by unfold First;decide +kernel
  have a : Parameters 21978 6950 194 23 376 0 12 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K0.m6950 K1.m6950 K2.m6950 K3.m6950 K4.m6950

theorem verified : Upper.Checked [6950] :=
  (Upper.Checked.cons m6950 Upper.Checked.nil)

end Top6950
end
end EPI.Roster.Upper
