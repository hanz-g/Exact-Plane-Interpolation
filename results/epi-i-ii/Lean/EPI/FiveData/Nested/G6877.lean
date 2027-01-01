import EPI.FiveData.Parts.G6877K0
import EPI.FiveData.Parts.G6877K1
import EPI.FiveData.Parts.G6877K2
import EPI.FiveData.Parts.G6877K3
import EPI.FiveData.Parts.G6877K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [6877, 6883, 6889]. -/
namespace EPI.Roster.Five.G6877
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass6877 : CheckedAt 6877 :=
  pass 6877 21747 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m6877 K0.m6877 K1.m6877 K2.m6877 K3.m6877

theorem pass6883 : CheckedAt 6883 :=
  pass 6883 21766 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m6883 K3.m6883 K4.m6883 K0.m6883 K1.m6883

theorem pass6889 : CheckedAt 6889 :=
  pass 6889 21785 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m6889 K1.m6889 K2.m6889 K3.m6889 K4.m6889

theorem verified : Checked [6877, 6883, 6889] :=
  (Checked.cons pass6877 (Checked.cons pass6883 (Checked.cons pass6889 Checked.nil)))

end
end EPI.Roster.Five.G6877
