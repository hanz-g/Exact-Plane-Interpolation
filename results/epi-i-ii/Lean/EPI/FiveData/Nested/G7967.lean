import EPI.FiveData.Parts.G7967K0
import EPI.FiveData.Parts.G7967K1
import EPI.FiveData.Parts.G7967K2
import EPI.FiveData.Parts.G7967K3
import EPI.FiveData.Parts.G7967K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [7967, 7973]. -/
namespace EPI.Roster.Five.G7967
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass7967 : CheckedAt 7967 :=
  pass 7967 25194 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m7967 K3.m7967 K4.m7967 K0.m7967 K1.m7967

theorem pass7973 : CheckedAt 7973 :=
  pass 7973 25213 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m7973 K1.m7973 K2.m7973 K3.m7973 K4.m7973

theorem verified : Checked [7967, 7973] :=
  (Checked.cons pass7967 (Checked.cons pass7973 Checked.nil))

end
end EPI.Roster.Five.G7967
