import EPI.FiveData.Parts.G7863K0
import EPI.FiveData.Parts.G7863K1
import EPI.FiveData.Parts.G7863K2
import EPI.FiveData.Parts.G7863K3
import EPI.FiveData.Parts.G7863K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [7863, 7869, 7875, 7881, 7887]. -/
namespace EPI.Roster.Five.G7863
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass7863 : CheckedAt 7863 :=
  pass 7863 24865 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K3.m7863 K4.m7863 K0.m7863 K1.m7863 K2.m7863

theorem pass7869 : CheckedAt 7869 :=
  pass 7869 24884 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K1.m7869 K2.m7869 K3.m7869 K4.m7869 K0.m7869

theorem pass7875 : CheckedAt 7875 :=
  pass 7875 24903 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m7875 K0.m7875 K1.m7875 K2.m7875 K3.m7875

theorem pass7881 : CheckedAt 7881 :=
  pass 7881 24922 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m7881 K3.m7881 K4.m7881 K0.m7881 K1.m7881

theorem pass7887 : CheckedAt 7887 :=
  pass 7887 24941 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m7887 K1.m7887 K2.m7887 K3.m7887 K4.m7887

theorem verified : Checked [7863, 7869, 7875, 7881, 7887] :=
  (Checked.cons pass7863 (Checked.cons pass7869 (Checked.cons pass7875 (Checked.cons pass7881 (Checked.cons pass7887 Checked.nil)))))

end
end EPI.Roster.Five.G7863
