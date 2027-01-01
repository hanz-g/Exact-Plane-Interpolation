import EPI.FiveData.Parts.G7937K0
import EPI.FiveData.Parts.G7937K1
import EPI.FiveData.Parts.G7937K2
import EPI.FiveData.Parts.G7937K3
import EPI.FiveData.Parts.G7937K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [7937, 7943, 7949, 7955, 7961]. -/
namespace EPI.Roster.Five.G7937
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass7937 : CheckedAt 7937 :=
  pass 7937 25099 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K3.m7937 K4.m7937 K0.m7937 K1.m7937 K2.m7937

theorem pass7943 : CheckedAt 7943 :=
  pass 7943 25118 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K1.m7943 K2.m7943 K3.m7943 K4.m7943 K0.m7943

theorem pass7949 : CheckedAt 7949 :=
  pass 7949 25137 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m7949 K0.m7949 K1.m7949 K2.m7949 K3.m7949

theorem pass7955 : CheckedAt 7955 :=
  pass 7955 25156 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m7955 K3.m7955 K4.m7955 K0.m7955 K1.m7955

theorem pass7961 : CheckedAt 7961 :=
  pass 7961 25175 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m7961 K1.m7961 K2.m7961 K3.m7961 K4.m7961

theorem verified : Checked [7937, 7943, 7949, 7955, 7961] :=
  (Checked.cons pass7937 (Checked.cons pass7943 (Checked.cons pass7949 (Checked.cons pass7955 (Checked.cons pass7961 Checked.nil)))))

end
end EPI.Roster.Five.G7937
