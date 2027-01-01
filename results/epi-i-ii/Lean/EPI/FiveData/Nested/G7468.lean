import EPI.FiveData.Parts.G7468K0
import EPI.FiveData.Parts.G7468K1
import EPI.FiveData.Parts.G7468K2
import EPI.FiveData.Parts.G7468K3
import EPI.FiveData.Parts.G7468K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [7468, 7474]. -/
namespace EPI.Roster.Five.G7468
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass7468 : CheckedAt 7468 :=
  pass 7468 23616 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m7468 K3.m7468 K4.m7468 K0.m7468 K1.m7468

theorem pass7474 : CheckedAt 7474 :=
  pass 7474 23635 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m7474 K1.m7474 K2.m7474 K3.m7474 K4.m7474

theorem verified : Checked [7468, 7474] :=
  (Checked.cons pass7468 (Checked.cons pass7474 Checked.nil))

end
end EPI.Roster.Five.G7468
