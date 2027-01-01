import EPI.FiveData.Parts.G7635K0
import EPI.FiveData.Parts.G7635K1
import EPI.FiveData.Parts.G7635K2
import EPI.FiveData.Parts.G7635K3
import EPI.FiveData.Parts.G7635K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [7635, 7641, 7647, 7653, 7659, 7665]. -/
namespace EPI.Roster.Five.G7635
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass7635 : CheckedAt 7635 :=
  pass 7635 24144 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m7635 K1.m7635 K2.m7635 K3.m7635 K4.m7635

theorem pass7641 : CheckedAt 7641 :=
  pass 7641 24163 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K3.m7641 K4.m7641 K0.m7641 K1.m7641 K2.m7641

theorem pass7647 : CheckedAt 7647 :=
  pass 7647 24182 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K1.m7647 K2.m7647 K3.m7647 K4.m7647 K0.m7647

theorem pass7653 : CheckedAt 7653 :=
  pass 7653 24201 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m7653 K0.m7653 K1.m7653 K2.m7653 K3.m7653

theorem pass7659 : CheckedAt 7659 :=
  pass 7659 24220 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m7659 K3.m7659 K4.m7659 K0.m7659 K1.m7659

theorem pass7665 : CheckedAt 7665 :=
  pass 7665 24239 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m7665 K1.m7665 K2.m7665 K3.m7665 K4.m7665

theorem verified : Checked [7635, 7641, 7647, 7653, 7659, 7665] :=
  (Checked.cons pass7635 (Checked.cons pass7641 (Checked.cons pass7647 (Checked.cons pass7653 (Checked.cons pass7659 (Checked.cons pass7665 Checked.nil))))))

end
end EPI.Roster.Five.G7635
