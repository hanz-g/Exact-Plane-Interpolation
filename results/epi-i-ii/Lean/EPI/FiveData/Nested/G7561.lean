import EPI.FiveData.Parts.G7561K0
import EPI.FiveData.Parts.G7561K1
import EPI.FiveData.Parts.G7561K2
import EPI.FiveData.Parts.G7561K3
import EPI.FiveData.Parts.G7561K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [7561, 7567, 7573, 7579, 7585, 7591]. -/
namespace EPI.Roster.Five.G7561
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass7561 : CheckedAt 7561 :=
  pass 7561 23910 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m7561 K1.m7561 K2.m7561 K3.m7561 K4.m7561

theorem pass7567 : CheckedAt 7567 :=
  pass 7567 23929 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K3.m7567 K4.m7567 K0.m7567 K1.m7567 K2.m7567

theorem pass7573 : CheckedAt 7573 :=
  pass 7573 23948 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K1.m7573 K2.m7573 K3.m7573 K4.m7573 K0.m7573

theorem pass7579 : CheckedAt 7579 :=
  pass 7579 23967 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m7579 K0.m7579 K1.m7579 K2.m7579 K3.m7579

theorem pass7585 : CheckedAt 7585 :=
  pass 7585 23986 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m7585 K3.m7585 K4.m7585 K0.m7585 K1.m7585

theorem pass7591 : CheckedAt 7591 :=
  pass 7591 24005 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m7591 K1.m7591 K2.m7591 K3.m7591 K4.m7591

theorem verified : Checked [7561, 7567, 7573, 7579, 7585, 7591] :=
  (Checked.cons pass7561 (Checked.cons pass7567 (Checked.cons pass7573 (Checked.cons pass7579 (Checked.cons pass7585 (Checked.cons pass7591 Checked.nil))))))

end
end EPI.Roster.Five.G7561
