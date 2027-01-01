import EPIActualNativePullbackSections

/-! The basis property of the actual pulled-back section is invariant
under the pinned pullback composition, with its real scalar rings. -/
namespace BiranII.NativePulledSectionBasis
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules EPI.ActualNativePullbackSections
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

def NativeSectionBasis {X : Scheme.{u}} (M : X.Modules) (U : X.Opens) (s : Γ(M,U)) : Prop :=
  Function.Bijective (fun c : Γ(X,U) => c • s)

set_option linter.dupNamespace false in
abbrev NativePulledSectionBasis {X Y : Scheme.{u}} (f : Y ⟶ X) (M : X.Modules)
    (U : X.Opens) (s : Γ(M,U)) : Prop :=
  NativeSectionBasis ((pullback f).obj M) (f ⁻¹ᵁ U) (actualNativePullSection f M U s)

theorem native_section_basis_map_iso_iff
    {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N) (U : X.Opens) (s : Γ(M,U)) :
    NativeSectionBasis N U (e.hom.app U s) ↔ NativeSectionBasis M U s := by
  let E := e.hom.app U
  have hE : Function.Bijective E := ConcreteCategory.bijective_of_isIso E
  have he : (fun c : Γ(X,U) => E (c • s)) = fun c => c • E s :=
    funext fun c => Scheme.Modules.Hom.app_smul e.hom c s
  change Function.Bijective (fun c : Γ(X,U) => c • E s) ↔
    Function.Bijective (fun c : Γ(X,U) => c • s)
  rw [← he]
  exact Function.Bijective.of_comp_iff' hE (fun c : Γ(X,U) => c • s)

theorem actual_native_pulled_basis_comp_iff
    {X Y Z : Scheme.{u}} (g : Y ⟶ X) (f : Z ⟶ Y) (M : X.Modules)
    (U : X.Opens) (s : Γ(M,U)) :
    NativePulledSectionBasis f ((pullback g).obj M) (g ⁻¹ᵁ U)
      (actualNativePullSection g M U s) ↔ NativePulledSectionBasis (f ≫ g) M U s := by
  let E := ((pullbackComp f g).app M).symm
  have h := actualNativePullSection_comp g f M U s
  change NativeSectionBasis ((pullback g ⋙ pullback f).obj M) ((f ≫ g) ⁻¹ᵁ U)
      (actualNativePullSection f ((pullback g).obj M) (g ⁻¹ᵁ U) (actualNativePullSection g M U s)) ↔ _
  rw [← h]
  exact native_section_basis_map_iso_iff E ((f ≫ g) ⁻¹ᵁ U) (actualNativePullSection (f ≫ g) M U s)

end
end BiranII.NativePulledSectionBasis
