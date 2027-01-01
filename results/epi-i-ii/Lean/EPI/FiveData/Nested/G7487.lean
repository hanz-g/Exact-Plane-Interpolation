import EPI.FiveData.Parts.G7487K0
import EPI.FiveData.Parts.G7487K1
import EPI.FiveData.Parts.G7487K2
import EPI.FiveData.Parts.G7487K3
import EPI.FiveData.Parts.G7487K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [7487, 7493, 7499, 7505, 7511, 7517]. -/
namespace EPI.Roster.Five.G7487
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass7487 : CheckedAt 7487 :=
  pass 7487 23676 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m7487 K1.m7487 K2.m7487 K3.m7487 K4.m7487

theorem pass7493 : CheckedAt 7493 :=
  pass 7493 23695 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K3.m7493 K4.m7493 K0.m7493 K1.m7493 K2.m7493

theorem pass7499 : CheckedAt 7499 :=
  pass 7499 23714 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K1.m7499 K2.m7499 K3.m7499 K4.m7499 K0.m7499

theorem pass7505 : CheckedAt 7505 :=
  pass 7505 23733 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m7505 K0.m7505 K1.m7505 K2.m7505 K3.m7505

theorem pass7511 : CheckedAt 7511 :=
  pass 7511 23752 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m7511 K3.m7511 K4.m7511 K0.m7511 K1.m7511

theorem pass7517 : CheckedAt 7517 :=
  pass 7517 23771 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m7517 K1.m7517 K2.m7517 K3.m7517 K4.m7517

theorem verified : Checked [7487, 7493, 7499, 7505, 7511, 7517] :=
  (Checked.cons pass7487 (Checked.cons pass7493 (Checked.cons pass7499 (Checked.cons pass7505 (Checked.cons pass7511 (Checked.cons pass7517 Checked.nil))))))

end
end EPI.Roster.Five.G7487
