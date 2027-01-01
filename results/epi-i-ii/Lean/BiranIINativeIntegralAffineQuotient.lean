import BiranIINativeFramedAffineQuotientLifts
import Mathlib.AlgebraicGeometry.Properties

/-! The already-verified nonempty integral framed affine lift, extended
to the literal empty affine open. Separate from any Proj telescope. -/
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open BiranII.NativeFramedAffineQuotientLifts
open scoped AlgebraicGeometry

namespace BiranII.NativeIntegralAffineQuotient
universe u
set_option autoImplicit false
noncomputable section

theorem native_framed_affine_quotient_lifts_on_integral
    {X : Scheme.{u}} [IsIntegral X] (S : ShortComplex X.Modules) (hE : S.Exact)
    [Mono S.f] [Epi S.g] (U : X.Opens) (hU : IsAffineOpen U)
    (e : SheafOfModules.unit U.toScheme.ringCatSheaf ≅ S.X₁.restrict U.ι) :
    Function.Surjective (S.g.app U) := by
  by_cases h : Nonempty U
  · let _ : Nonempty U := h
    exact actual_native_framed_integral_affine_quotient_lifts S hE U hU e
  · have hU0 : U = ⊥ := by
      ext x
      exact ⟨fun hx => False.elim (h ⟨⟨x,hx⟩⟩),fun hx => False.elim hx⟩
    subst U
    let _ : Subsingleton Γ(S.X₃,⊥) := Module.subsingleton Γ(X,⊥) _
    intro s
    exact ⟨0,Subsingleton.elim _ _⟩


end
end BiranII.NativeIntegralAffineQuotient
