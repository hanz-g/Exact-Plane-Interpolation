import BiranIINativePulledSectionBasis
import BiranIINativeOpenUnitSectionBijection

/-! A basis of one section on an actual ambient open is detected by
its genuine open pullback; the section and scalar maps are both invertible. -/
namespace BiranII.NativePulledSectionBasis
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules EPI.ActualNativePullbackSections
open BiranII.NativeOpenUnitSectionBijection
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_open_pulled_basis_iff
    {X : Scheme.{u}} (U V : X.Opens) (hVU : V ≤ U) (M : X.Modules) (s : Γ(M,V)) :
    NativePulledSectionBasis U.ι M V s ↔ NativeSectionBasis M V s := by
  let i : U.toScheme ⟶ X := U.ι
  let W := i ⁻¹ᵁ V
  let M' := (pullback i).obj M
  let g : Γ(X,V) ⟶ Γ(U.toScheme,W) := i.app V
  let q : Γ(M,V) → Γ(M',W) := actualNativePullSection i M V
  have hR : V ≤ i.opensRange := hVU.trans U.opensRange_ι.symm.le
  let _ : IsIso g := Scheme.Hom.isIso_app i V hR
  have hG : Function.Bijective g := ConcreteCategory.bijective_of_isIso g
  have hQ : Function.Bijective q := actual_native_open_unit_section_bijective U V hVU M
  let a : Γ(X,V) → Γ(M,V) := fun c => c • s
  let b : Γ(U.toScheme,W) → Γ(M',W) := fun c => c • q s
  have h : (fun c : Γ(X,V) => q (a c)) = fun c => b (g c) :=
    funext fun c => actualNativePullSection_mul i M V c s
  change Function.Bijective b ↔ Function.Bijective a
  have hG' : Function.Bijective (fun c : Γ(X,V) => b (g c)) ↔ Function.Bijective b :=
    Function.Bijective.of_comp_iff b hG
  have hQ' : Function.Bijective (fun c : Γ(X,V) => q (a c)) ↔ Function.Bijective a :=
    Function.Bijective.of_comp_iff' hQ a
  constructor
  · intro hb
    exact hQ'.mp ((congrArg Function.Bijective h).mpr (hG'.mpr hb))
  · intro ha
    exact hG'.mp ((congrArg Function.Bijective h).mp (hQ'.mpr ha))

end
end BiranII.NativePulledSectionBasis
