import EPI.FiveData.Parts.G6495K0
import EPI.FiveData.Parts.G6495K1
import EPI.FiveData.Parts.G6495K2
import EPI.FiveData.Parts.G6495K3
import EPI.FiveData.Parts.G6495K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [6495, 6501, 6507, 6513, 6519]. -/
namespace EPI.Roster.Five.G6495
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass6495 : CheckedAt 6495 :=
  pass 6495 20539 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K3.m6495 K4.m6495 K0.m6495 K1.m6495 K2.m6495

theorem pass6501 : CheckedAt 6501 :=
  pass 6501 20558 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K1.m6501 K2.m6501 K3.m6501 K4.m6501 K0.m6501

theorem pass6507 : CheckedAt 6507 :=
  pass 6507 20577 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m6507 K0.m6507 K1.m6507 K2.m6507 K3.m6507

theorem pass6513 : CheckedAt 6513 :=
  pass 6513 20596 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m6513 K3.m6513 K4.m6513 K0.m6513 K1.m6513

theorem pass6519 : CheckedAt 6519 :=
  pass 6519 20615 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m6519 K1.m6519 K2.m6519 K3.m6519 K4.m6519

theorem verified : Checked [6495, 6501, 6507, 6513, 6519] :=
  (Checked.cons pass6495 (Checked.cons pass6501 (Checked.cons pass6507 (Checked.cons pass6513 (Checked.cons pass6519 Checked.nil)))))

end
end EPI.Roster.Five.G6495
