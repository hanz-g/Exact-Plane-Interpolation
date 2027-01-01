import EPI.FiveData.Parts.Top5927K0
import EPI.FiveData.Parts.Top5927K1
import EPI.FiveData.Parts.Top5927K2
import EPI.FiveData.Parts.Top5927K3
import EPI.FiveData.Parts.Top5927K4
import EPI.UpperInputs
import EPI.WideCheck

namespace EPI.Roster.Upper
open EPI.Sextic EPI.Roster.Five
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Top5927


theorem m5927 : At 5927 := by
  have f : First 18743 5927 := by unfold First;decide +kernel
  have a : Parameters 18743 5927 164 23 319 5 9 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K0.m5927 K1.m5927 K2.m5927 K3.m5927 K4.m5927

theorem verified : Upper.Checked [5927] :=
  (Upper.Checked.cons m5927 Upper.Checked.nil)

end Top5927
end
end EPI.Roster.Upper
