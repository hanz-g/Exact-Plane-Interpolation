import EPI.FiveData.Parts.G6723K0
import EPI.FiveData.Parts.G6723K1
import EPI.FiveData.Parts.G6723K2
import EPI.FiveData.Parts.G6723K3
import EPI.FiveData.Parts.G6723K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [6723, 6729, 6735, 6741]. -/
namespace EPI.Roster.Five.G6723
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass6723 : CheckedAt 6723 :=
  pass 6723 21260 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K1.m6723 K2.m6723 K3.m6723 K4.m6723 K0.m6723

theorem pass6729 : CheckedAt 6729 :=
  pass 6729 21279 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m6729 K0.m6729 K1.m6729 K2.m6729 K3.m6729

theorem pass6735 : CheckedAt 6735 :=
  pass 6735 21298 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m6735 K3.m6735 K4.m6735 K0.m6735 K1.m6735

theorem pass6741 : CheckedAt 6741 :=
  pass 6741 21317 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m6741 K1.m6741 K2.m6741 K3.m6741 K4.m6741

theorem verified : Checked [6723, 6729, 6735, 6741] :=
  (Checked.cons pass6723 (Checked.cons pass6729 (Checked.cons pass6735 (Checked.cons pass6741 Checked.nil))))

end
end EPI.Roster.Five.G6723
