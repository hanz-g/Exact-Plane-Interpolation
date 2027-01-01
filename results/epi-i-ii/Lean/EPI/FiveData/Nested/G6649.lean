import EPI.FiveData.Parts.G6649K0
import EPI.FiveData.Parts.G6649K1
import EPI.FiveData.Parts.G6649K2
import EPI.FiveData.Parts.G6649K3
import EPI.FiveData.Parts.G6649K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [6649, 6655, 6661, 6667]. -/
namespace EPI.Roster.Five.G6649
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass6649 : CheckedAt 6649 :=
  pass 6649 21026 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K1.m6649 K2.m6649 K3.m6649 K4.m6649 K0.m6649

theorem pass6655 : CheckedAt 6655 :=
  pass 6655 21045 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m6655 K0.m6655 K1.m6655 K2.m6655 K3.m6655

theorem pass6661 : CheckedAt 6661 :=
  pass 6661 21064 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m6661 K3.m6661 K4.m6661 K0.m6661 K1.m6661

theorem pass6667 : CheckedAt 6667 :=
  pass 6667 21083 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m6667 K1.m6667 K2.m6667 K3.m6667 K4.m6667

theorem verified : Checked [6649, 6655, 6661, 6667] :=
  (Checked.cons pass6649 (Checked.cons pass6655 (Checked.cons pass6661 (Checked.cons pass6667 Checked.nil))))

end
end EPI.Roster.Five.G6649
