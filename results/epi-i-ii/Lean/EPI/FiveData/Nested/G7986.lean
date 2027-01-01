import EPI.FiveData.Parts.G7986K0
import EPI.FiveData.Parts.G7986K1
import EPI.FiveData.Parts.G7986K2
import EPI.FiveData.Parts.G7986K3
import EPI.FiveData.Parts.G7986K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [7986, 7992, 7998, 8004, 8010]. -/
namespace EPI.Roster.Five.G7986
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass7986 : CheckedAt 7986 :=
  pass 7986 25254 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K3.m7986 K4.m7986 K0.m7986 K1.m7986 K2.m7986

theorem pass7992 : CheckedAt 7992 :=
  pass 7992 25273 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K1.m7992 K2.m7992 K3.m7992 K4.m7992 K0.m7992

theorem pass7998 : CheckedAt 7998 :=
  pass 7998 25292 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m7998 K0.m7998 K1.m7998 K2.m7998 K3.m7998

theorem pass8004 : CheckedAt 8004 :=
  pass 8004 25311 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m8004 K3.m8004 K4.m8004 K0.m8004 K1.m8004

theorem pass8010 : CheckedAt 8010 :=
  pass 8010 25330 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m8010 K1.m8010 K2.m8010 K3.m8010 K4.m8010

theorem verified : Checked [7986, 7992, 7998, 8004, 8010] :=
  (Checked.cons pass7986 (Checked.cons pass7992 (Checked.cons pass7998 (Checked.cons pass8004 (Checked.cons pass8010 Checked.nil)))))

end
end EPI.Roster.Five.G7986
