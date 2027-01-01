import EPI.FiveData.Parts.G7980K0
import EPI.FiveData.Parts.G7980K1
import EPI.FiveData.Parts.G7980K2
import EPI.FiveData.Parts.G7980K3
import EPI.FiveData.Parts.G7980K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [7980]. -/
namespace EPI.Roster.Five.G7980
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass7980 : CheckedAt 7980 :=
  pass 7980 25235 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m7980 K1.m7980 K2.m7980 K3.m7980 K4.m7980

theorem verified : Checked [7980] :=
  (Checked.cons pass7980 Checked.nil)

end
end EPI.Roster.Five.G7980
