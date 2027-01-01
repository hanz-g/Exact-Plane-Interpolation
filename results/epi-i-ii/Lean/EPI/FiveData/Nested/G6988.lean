import EPI.FiveData.Parts.G6988K0
import EPI.FiveData.Parts.G6988K1
import EPI.FiveData.Parts.G6988K2
import EPI.FiveData.Parts.G6988K3
import EPI.FiveData.Parts.G6988K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [6988, 6994, 7000, 7006, 7012, 7018]. -/
namespace EPI.Roster.Five.G6988
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass6988 : CheckedAt 6988 :=
  pass 6988 22098 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m6988 K1.m6988 K2.m6988 K3.m6988 K4.m6988

theorem pass6994 : CheckedAt 6994 :=
  pass 6994 22117 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K3.m6994 K4.m6994 K0.m6994 K1.m6994 K2.m6994

theorem pass7000 : CheckedAt 7000 :=
  pass 7000 22136 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K1.m7000 K2.m7000 K3.m7000 K4.m7000 K0.m7000

theorem pass7006 : CheckedAt 7006 :=
  pass 7006 22155 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m7006 K0.m7006 K1.m7006 K2.m7006 K3.m7006

theorem pass7012 : CheckedAt 7012 :=
  pass 7012 22174 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m7012 K3.m7012 K4.m7012 K0.m7012 K1.m7012

theorem pass7018 : CheckedAt 7018 :=
  pass 7018 22193 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m7018 K1.m7018 K2.m7018 K3.m7018 K4.m7018

theorem verified : Checked [6988, 6994, 7000, 7006, 7012, 7018] :=
  (Checked.cons pass6988 (Checked.cons pass6994 (Checked.cons pass7000 (Checked.cons pass7006 (Checked.cons pass7012 (Checked.cons pass7018 Checked.nil))))))

end
end EPI.Roster.Five.G6988
