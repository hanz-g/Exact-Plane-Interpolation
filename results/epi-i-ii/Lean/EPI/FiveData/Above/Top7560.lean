import EPI.FiveData.Parts.Top7560K0
import EPI.FiveData.Parts.Top7560K1
import EPI.FiveData.Parts.Top7560K2
import EPI.FiveData.Parts.Top7560K3
import EPI.FiveData.Parts.Top7560K4
import EPI.UpperInputs
import EPI.WideCheck

namespace EPI.Roster.Upper
open EPI.Sextic EPI.Roster.Five
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Top7560


theorem m7560 : At 7560 := by
  have f : First 23907 7560 := by unfold First;decide +kernel
  have a : Parameters 23907 7560 210 24 408 3 12 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K0.m7560 K1.m7560 K2.m7560 K3.m7560 K4.m7560

theorem verified : Upper.Checked [7560] :=
  (Upper.Checked.cons m7560 Upper.Checked.nil)

end Top7560
end
end EPI.Roster.Upper
