import EPI.FiveData.Parts.G6951K0
import EPI.FiveData.Parts.G6951K1
import EPI.FiveData.Parts.G6951K2
import EPI.FiveData.Parts.G6951K3
import EPI.FiveData.Parts.G6951K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [6951, 6957, 6963]. -/
namespace EPI.Roster.Five.G6951
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass6951 : CheckedAt 6951 :=
  pass 6951 21981 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m6951 K0.m6951 K1.m6951 K2.m6951 K3.m6951

theorem pass6957 : CheckedAt 6957 :=
  pass 6957 22000 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m6957 K3.m6957 K4.m6957 K0.m6957 K1.m6957

theorem pass6963 : CheckedAt 6963 :=
  pass 6963 22019 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m6963 K1.m6963 K2.m6963 K3.m6963 K4.m6963

theorem verified : Checked [6951, 6957, 6963] :=
  (Checked.cons pass6951 (Checked.cons pass6957 (Checked.cons pass6963 Checked.nil)))

end
end EPI.Roster.Five.G6951
