import EPI.FiveData.Parts.Top7899K0
import EPI.FiveData.Parts.Top7899K1
import EPI.FiveData.Parts.Top7899K2
import EPI.FiveData.Parts.Top7899K3
import EPI.FiveData.Parts.Top7899K4
import EPI.UpperInputs
import EPI.WideCheck

namespace EPI.Roster.Upper
open EPI.Sextic EPI.Roster.Five
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Top7899


theorem m7899 : At 7899 := by
  have f : First 24979 7899 := by unfold First;decide +kernel
  have a : Parameters 24979 7899 220 23 427 1 13 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K0.m7899 K1.m7899 K2.m7899 K3.m7899 K4.m7899

theorem verified : Upper.Checked [7899] :=
  (Upper.Checked.cons m7899 Upper.Checked.nil)

end Top7899
end
end EPI.Roster.Upper
