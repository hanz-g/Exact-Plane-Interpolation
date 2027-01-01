import EPIPaperISectionCurveImage

/-! Identify residual Cartier divisors by their line-bundle class and rigidity. -/
namespace EPI.Incidence.Coble.SectionCurve
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies (SpecOf)
open Scheme.IdealSheafData Scheme.Modules
open TauCeti.AlgebraicGeometry
open EPI.Incidence.Coble.Hypersurface (principal)
open EPI.Incidence.Coble.PlaneBase (ofRing)
universe u
variable {X Y : Scheme.{u}} {R S : Type u} [CommRing R] [CommRing S]

open TauCeti.AlgebraicGeometry.LineBundleClass
open EPI.ActualNormalConnecting
variable {K : Type u} [Field K] [X.Over (Spec (.of K))]
variable [IsIntegral X] {I J : X.IdealSheafData}

theorem residual_class (L : InvertibleSheaf X) (s : Γ(L.obj,⊤))
    (hs : s ≠ 0) (e : L.zeroIdealSheaf s = I * J) :
    ∃ (hI : I.IsEffectiveCartier) (hJ : J.IsEffectiveCartier),
      mk hJ.toInvertibleSheaf = (mk L * mk hI.toInvertibleSheaf)⁻¹ := by
  have c : (I * J).IsEffectiveCartier := e ▸ L.isEffectiveCartier_zeroIdealSheaf hs
  have w := ((L.exists_ne_zero_zeroIdealSheaf_eq_iff (I * J)).mp ⟨s,hs,e⟩).choose_spec
  have t := (mk_toInvertibleSheaf_mul c.of_mul_left c.of_mul_right).symm.trans w
  refine ⟨c.of_mul_left,c.of_mul_right,?_⟩
  rw [mul_inv_rev,← t,inv_mul_cancel_left]

end
end EPI.Incidence.Coble.SectionCurve
