import BiranIINativePushforwardTwoArmExact

/-! Assemble the genuine direct-image short exact row from principal
section lifts themselves. This avoids re-elaborating the source affine
frames on the ambient scheme after they were verified on actual chart
isomorphisms. -/
namespace BiranII.NativePushforwardAffinePrincipalLifts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open BiranII.NativePushforwardTwoArmExact BiranII.NativePushforwardEpiBasis
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v
theorem actual_native_pushforward_shortExact_of_affine_principal_lifts
    {X Y : Scheme.{u}} (p : X ⟶ Y) (S : ShortComplex X.Modules) (hS : S.ShortExact)
    {ι : Type v} (D : ι → Y.Opens) (hAff : ∀ i, IsAffineOpen (D i))
    (hCov : (⨆ i, D i) = ⊤)
    (hL : ∀ (i : ι) (s : Γ(Y,D i)), Function.Surjective (S.g.app (p ⁻¹ᵁ (Y.basicOpen s)))) :
    (S.map (Scheme.Modules.pushforward p)).ShortExact := by
  let _ : Mono S.f := hS.mono_f
  let _ : Epi S.g := hS.epi_g
  let B : (Σ i : ι, Γ(Y,D i)) → Y.Opens := fun a => Y.basicOpen a.2
  have hB : Opens.IsBasis (Set.range B) := actual_affine_cover_principal_basis D hAff hCov
  have hLift (a : Σ i : ι, Γ(Y,D i)) : Function.Surjective (S.g.app (p ⁻¹ᵁ B a)) :=
    hL a.1 a.2
  let F := Scheme.Modules.pushforward p
  have hEpi : Epi (F.map S.g) :=
    actual_native_pushforward_epi_of_basis_section_lifts p S.g B hB hLift
  have hExact : (S.map F).Exact := hS.exact.map_of_mono_of_preservesKernel F inferInstance inferInstance
  have hMono : Mono (F.map S.f) := inferInstance
  exact ShortComplex.ShortExact.mk' hExact hMono hEpi

end
end BiranII.NativePushforwardAffinePrincipalLifts
