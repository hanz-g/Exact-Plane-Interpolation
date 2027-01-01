import BiranIINativeIntegralAffineQuotient

/-! The actual two-open quotient-lift gluing over an integral scheme,
separated from any concrete projective chart telescope. Both local
quotient lifts and exactness on the actual overlap are previously
checked providers. The actual kernel difference is the only remaining
gluing condition. -/
namespace BiranII.NativeFramedTwoOpenQuotientLift
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open BiranII.NativeIntegralAffineQuotient BiranII.NativeTwoOpenSectionLift
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_framed_two_open_shortExact_quotient_lift
    {X : Scheme.{u}} [IsIntegral X] (S : ShortComplex X.Modules) (hS : S.ShortExact)
    (U V : X.Opens) (hCov : (⊤ : X.Opens) ≤ U ⊔ V)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (eU : SheafOfModules.unit U.toScheme.ringCatSheaf ≅ S.X₁.restrict U.ι)
    (eV : SheafOfModules.unit V.toScheme.ringCatSheaf ≅ S.X₁.restrict V.ι)
    (hd : Function.Surjective (fun p : Γ(S.X₁,U) × Γ(S.X₁,V) =>
      S.X₁.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op p.1 -
      S.X₁.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op p.2)) :
    Function.Surjective (S.g.app ⊤) := by
  let _ : Mono S.f := hS.mono_f
  let _ : Epi S.g := hS.epi_g
  have hL : Function.Surjective (S.g.app U) :=
    native_framed_affine_quotient_lifts_on_integral S hS.exact U hU eU
  have hR : Function.Surjective (S.g.app V) :=
    native_framed_affine_quotient_lifts_on_integral S hS.exact V hV eV
  have hE : Function.Exact (S.f.app (U ⊓ V)) (S.g.app (U ⊓ V)) :=
    native_sections_exact_of_mono_exact S hS.exact (U ⊓ V)
  exact native_sections_lift_of_two_open_difference S.f S.g S.zero U V ⊤
    (homOfLE le_top) (homOfLE le_top) hCov hL hR hE hd

end
end BiranII.NativeFramedTwoOpenQuotientLift
