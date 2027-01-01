import EPI.FiveData.Parts.Top7751K0
import EPI.FiveData.Parts.Top7751K1
import EPI.FiveData.Parts.Top7751K2
import EPI.FiveData.Parts.Top7751K3
import EPI.FiveData.Parts.Top7751K4
import EPI.UpperInputs
import EPI.WideCheck

namespace EPI.Roster.Upper
open EPI.Sextic EPI.Roster.Five
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Top7751


theorem m7751 : At 7751 := by
  have f : First 24511 7751 := by unfold First;decide +kernel
  have a : Parameters 24511 7751 216 25 419 1 13 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K0.m7751 K1.m7751 K2.m7751 K3.m7751 K4.m7751

theorem verified : Upper.Checked [7751] :=
  (Upper.Checked.cons m7751 Upper.Checked.nil)

end Top7751
end
end EPI.Roster.Upper
