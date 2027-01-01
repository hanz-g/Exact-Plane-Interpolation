import EPI.FiveData.Parts.G7024K0
import EPI.FiveData.Parts.G7024K1
import EPI.FiveData.Parts.G7024K2
import EPI.FiveData.Parts.G7024K3
import EPI.FiveData.Parts.G7024K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [7024]. -/
namespace EPI.Roster.Five.G7024
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass7024 : CheckedAt 7024 :=
  pass 7024 22212 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m7024 K1.m7024 K2.m7024 K3.m7024 K4.m7024

theorem verified : Checked [7024] :=
  (Checked.cons pass7024 Checked.nil)

end
end EPI.Roster.Five.G7024
