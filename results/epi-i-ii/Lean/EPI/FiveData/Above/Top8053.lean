import EPI.FiveData.Parts.Top8053K0
import EPI.FiveData.Parts.Top8053K1
import EPI.FiveData.Parts.Top8053K2
import EPI.FiveData.Parts.Top8053K3
import EPI.FiveData.Parts.Top8053K4
import EPI.UpperInputs
import EPI.WideCheck

namespace EPI.Roster.Upper
open EPI.Sextic EPI.Roster.Five
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Top8053


theorem m8053 : At 8053 := by
  have f : First 25466 8053 := by unfold First;decide +kernel
  have a : Parameters 25466 8053 224 24 435 2 13 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K0.m8053 K1.m8053 K2.m8053 K3.m8053 K4.m8053

theorem verified : Upper.Checked [8053] :=
  (Upper.Checked.cons m8053 Upper.Checked.nil)

end Top8053
end
end EPI.Roster.Upper
