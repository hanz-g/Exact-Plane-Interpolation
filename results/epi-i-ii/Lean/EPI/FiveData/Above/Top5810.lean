import EPI.FiveData.Parts.Top5810K0
import EPI.FiveData.Parts.Top5810K1
import EPI.FiveData.Parts.Top5810K2
import EPI.FiveData.Parts.Top5810K3
import EPI.FiveData.Parts.Top5810K4
import EPI.UpperInputs
import EPI.WideCheck

namespace EPI.Roster.Upper
open EPI.Sextic EPI.Roster.Five
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Top5810


theorem m5810 : At 5810 := by
  have f : First 18373 5810 := by unfold First;decide +kernel
  have a : Parameters 18373 5810 162 22 314 1 10 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K0.m5810 K1.m5810 K2.m5810 K3.m5810 K4.m5810

theorem verified : Upper.Checked [5810] :=
  (Upper.Checked.cons m5810 Upper.Checked.nil)

end Top5810
end
end EPI.Roster.Upper
