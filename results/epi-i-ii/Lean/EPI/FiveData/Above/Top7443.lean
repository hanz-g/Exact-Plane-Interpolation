import EPI.FiveData.Parts.Top7443K0
import EPI.FiveData.Parts.Top7443K1
import EPI.FiveData.Parts.Top7443K2
import EPI.FiveData.Parts.Top7443K3
import EPI.FiveData.Parts.Top7443K4
import EPI.UpperInputs
import EPI.WideCheck

namespace EPI.Roster.Upper
open EPI.Sextic EPI.Roster.Five
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Top7443


theorem m7443 : At 7443 := by
  have f : First 23537 7443 := by unfold First;decide +kernel
  have a : Parameters 23537 7443 206 22 401 5 11 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K0.m7443 K1.m7443 K2.m7443 K3.m7443 K4.m7443

theorem verified : Upper.Checked [7443] :=
  (Upper.Checked.cons m7443 Upper.Checked.nil)

end Top7443
end
end EPI.Roster.Upper
