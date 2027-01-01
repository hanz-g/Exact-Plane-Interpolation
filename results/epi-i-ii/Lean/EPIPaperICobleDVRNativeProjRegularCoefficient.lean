import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! A coefficient whose image is nonzero in the actual graded domain
is regular on *every* open of its native Proj. This uses pointwise
homogeneous fractions and does not assume a projective integral-scheme
instance or any chosen affine chart. -/
noncomputable section

namespace EPIPaperI.CobleSecondBlowupChart
open AlgebraicGeometry CategoryTheory Opposite HomogeneousLocalization
open scoped AlgebraicGeometry

universe u
variable {R A : Type u} [CommRing R] [CommRing A] [IsDomain A] [Algebra R A]
  (G : ℕ → Submodule R A) [GradedAlgebra G]

abbrev nativeProjCoefficientSection (U : (Proj G).Opens) (r : R) : Γ(Proj G, U) :=
  (Proj.toSpecCoeff G).appLE ⊤ U le_top ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)

theorem nativeProjCoefficientSection_isRegular
    (U : (Proj G).Opens) (r : R) (hr : algebraMap R A r ≠ 0) :
    IsRegular (nativeProjCoefficientSection G U r) := by
  let c := nativeProjCoefficientSection G U r
  suffices hleft : IsLeftRegular c from
    (Commute.isRegular_iff (fun b : Γ(Proj G, U) => mul_comm c b)).mpr hleft
  intro a b h
  apply Subtype.ext
  funext x
  let Q := x.val.asHomogeneousIdeal.toIdeal
  let _ : Q.IsPrime := x.val.isPrime
  let L := Localization.AtPrime Q
  let _ : IsDomain L := IsLocalization.isDomain_of_local_atPrime (P := Q) inferInstance
  have hm : Q.primeCompl ≤ nonZeroDivisors A := Q.primeCompl_le_nonZeroDivisors
  have hi : Function.Injective (algebraMap A L) := IsLocalization.injective L hm
  have hc₀ : (c.val x).val = algebraMap A L (algebraMap R A r) := by
    change (((Proj.toSpecCoeff G).appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)).val
      ⟨x.val, trivial⟩).val = _
    exact (Proj.val_toSpecCoeff_appTop_apply G r ⟨x.val, trivial⟩).trans
      (Localization.mk_one_eq_algebraMap (algebraMap R A r))
  have hc : ((c.val x).val : L) ≠ 0 := by
    intro hzero
    exact hr (hi (hc₀.symm.trans (hzero.trans (map_zero _).symm)))
  have hv := congrArg (fun s : Γ(Proj G, U) => (s.val x).val) h
  change ((c.val x * a.val x).val : L) = (c.val x * b.val x).val at hv
  have hv' : ((c.val x).val : L) * (a.val x).val = (c.val x).val * (b.val x).val :=
    (HomogeneousLocalization.val_mul (c.val x) (a.val x)).symm.trans
      (hv.trans (HomogeneousLocalization.val_mul (c.val x) (b.val x)))
  exact HomogeneousLocalization.val_injective Q.primeCompl (mul_left_cancel₀ hc hv')

end EPIPaperI.CobleSecondBlowupChart
