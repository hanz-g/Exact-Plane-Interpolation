import TauCeti.RingTheory.ReesAlgebra.Grading
import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.TorsionFree

/-! A regular coefficient stays regular on the actual degree-zero Rees
chart. We never assume that the blowup projection is a flat morphism. -/
noncomputable section

namespace EPI.ActualPrincipalSpecialization
universe u
variable {A : Type u} [CommRing A]

/-- The base coefficient is regular in the Rees subalgebra, as seen on
every coefficient in its actual polynomial inclusion. -/
theorem isRegular_rees_coefficient (J : Ideal A) (r : A) (hr : IsRegular r) :
    IsRegular (algebraMap A (reesAlgebra J) r) := by
  apply (Commute.isRegular_iff (fun z => mul_comm (algebraMap A (reesAlgebra J) r) z)).mpr
  intro x y hxy
  apply Subtype.ext
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro n
  have h := congrArg (fun f : reesAlgebra J => (f : Polynomial A).coeff n) hxy
  change (Polynomial.C r * (x : Polynomial A)).coeff n =
    (Polynomial.C r * (y : Polynomial A)).coeff n at h
  exact hr.left ((Polynomial.coeff_C_mul (x : Polynomial A)).symm.trans
    (h.trans (Polynomial.coeff_C_mul (y : Polynomial A))))

/-- The same coefficient, obtained via the genuine grade-zero map into
the homogeneous localization, remains regular. The full localization is
flat over the Rees ring even without denominator regularity; the actual
degree-zero algebra embeds into it. -/
theorem isRegular_rees_homogeneous_chart_coefficient
    (J : Ideal A) (f : reesAlgebra J) (r : A) (hr : IsRegular r) :
    IsRegular (HomogeneousLocalization.fromZeroRingHom (reesAlgebra.grade J)
      (Submonoid.powers f) (reesAlgebra.gradeZeroEquiv J r)) := by
  let S := reesAlgebra J
  let C := Localization (Submonoid.powers f)
  let L := HomogeneousLocalization.Away (reesAlgebra.grade J) f
  let x : L := HomogeneousLocalization.fromZeroRingHom (reesAlgebra.grade J)
    (Submonoid.powers f) (reesAlgebra.gradeZeroEquiv J r)
  let rS : S := algebraMap A S r
  let _ : Module.Flat S C := IsLocalization.flat C (Submonoid.powers f)
  have hReg : IsSMulRegular C rS :=
    Module.Flat.isSMulRegular_of_isRegular (R := S) (M := C) (r := rS)
      (show IsRegular rS from isRegular_rees_coefficient J r hr)
  have hZero : (reesAlgebra.gradeZeroEquiv J r : S) = rS := by
    apply Subtype.ext
    change ((reesAlgebra.gradeZeroEquiv J r : S) : Polynomial A) = Polynomial.C r
    exact reesAlgebra.coe_gradeZeroEquiv J r
  have hRead : x.val = algebraMap S C rS := by
    change Localization.mk (reesAlgebra.gradeZeroEquiv J r : S) (1 : Submonoid.powers f) = _
    exact (Localization.mk_one_eq_algebraMap _).trans (congrArg (algebraMap S C) hZero)
  change IsRegular x
  apply (Commute.isRegular_iff (fun z : L => mul_comm x z)).mpr
  intro y z h
  apply HomogeneousLocalization.val_injective (Submonoid.powers f)
  apply hReg
  have hv : x.val * y.val = x.val * z.val :=
    (HomogeneousLocalization.val_mul x y).symm.trans
      ((congrArg (fun b : L => b.val) h).trans (HomogeneousLocalization.val_mul x z))
  have hh : algebraMap S C rS * y.val = algebraMap S C rS * z.val :=
    (congrArg (fun b : C => b * y.val) hRead).symm.trans
      (hv.trans (congrArg (fun b : C => b * z.val) hRead))
  exact (Algebra.smul_def rS (y.val : C)).trans
    (hh.trans (Algebra.smul_def rS (z.val : C)).symm)

end EPI.ActualPrincipalSpecialization
