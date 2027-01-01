import EPI.FiveData.Parts.G6969K0
import EPI.FiveData.Parts.G6969K1
import EPI.FiveData.Parts.G6969K2
import EPI.FiveData.Parts.G6969K3
import EPI.FiveData.Parts.G6969K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [6969, 6975, 6981]. -/
namespace EPI.Roster.Five.G6969
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass6969 : CheckedAt 6969 :=
  pass 6969 22038 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m6969 K0.m6969 K1.m6969 K2.m6969 K3.m6969

theorem pass6975 : CheckedAt 6975 :=
  pass 6975 22057 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m6975 K3.m6975 K4.m6975 K0.m6975 K1.m6975

theorem pass6981 : CheckedAt 6981 :=
  pass 6981 22076 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m6981 K1.m6981 K2.m6981 K3.m6981 K4.m6981

theorem verified : Checked [6969, 6975, 6981] :=
  (Checked.cons pass6969 (Checked.cons pass6975 (Checked.cons pass6981 Checked.nil)))

end
end EPI.Roster.Five.G6969
