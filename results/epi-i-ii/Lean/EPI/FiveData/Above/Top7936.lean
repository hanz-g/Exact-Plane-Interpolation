import EPI.FiveData.Parts.Top7936K0
import EPI.FiveData.Parts.Top7936K1
import EPI.FiveData.Parts.Top7936K2
import EPI.FiveData.Parts.Top7936K3
import EPI.FiveData.Parts.Top7936K4
import EPI.UpperInputs
import EPI.WideCheck

namespace EPI.Roster.Upper
open EPI.Sextic EPI.Roster.Five
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Top7936


theorem m7936 : At 7936 := by
  have f : First 25096 7936 := by unfold First;decide +kernel
  have a : Parameters 25096 7936 220 22 428 4 12 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K0.m7936 K1.m7936 K2.m7936 K3.m7936 K4.m7936

theorem verified : Upper.Checked [7936] :=
  (Upper.Checked.cons m7936 Upper.Checked.nil)

end Top7936
end
end EPI.Roster.Upper
