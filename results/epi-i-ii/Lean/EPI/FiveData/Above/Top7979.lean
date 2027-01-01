import EPI.FiveData.Parts.Top7979K0
import EPI.FiveData.Parts.Top7979K1
import EPI.FiveData.Parts.Top7979K2
import EPI.FiveData.Parts.Top7979K3
import EPI.FiveData.Parts.Top7979K4
import EPI.UpperInputs
import EPI.WideCheck

namespace EPI.Roster.Upper
open EPI.Sextic EPI.Roster.Five
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Top7979


theorem m7979 : At 7979 := by
  have f : First 25232 7979 := by unfold First;decide +kernel
  have a : Parameters 25232 7979 222 25 431 2 13 := by
    constructor <;> decide +kernel
  exact Upper.pass f a (by decide +kernel) K0.m7979 K1.m7979 K2.m7979 K3.m7979 K4.m7979

theorem verified : Upper.Checked [7979] :=
  (Upper.Checked.cons m7979 Upper.Checked.nil)

end Top7979
end
end EPI.Roster.Upper
