import EPI.FiveData.Parts.Top8090K0
import EPI.FiveData.Parts.Top8090K1
import EPI.FiveData.Parts.Top8090K2
import EPI.FiveData.Parts.Top8090K3
import EPI.FiveData.Parts.Top8090K4
import EPI.UpperInputs
import EPI.WideCheck

namespace EPI.Roster.Upper
open EPI.Sextic EPI.Roster.Five
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Top8090


theorem m8090 : At 8090 := by
  have f : First 25583 8090 := by unfold First;decide +kernel
  have a : Parameters 25583 8090 224 23 436 5 12 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K0.m8090 K1.m8090 K2.m8090 K3.m8090 K4.m8090

theorem verified : Upper.Checked [8090] :=
  (Upper.Checked.cons m8090 Upper.Checked.nil)

end Top8090
end
end EPI.Roster.Upper
