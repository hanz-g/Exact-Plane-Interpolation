import BiranIINativeTwoArmPrincipalQuotientLift
import BiranIINativePushforwardEpiBasis
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-! The genuine direct-image row is short exact from actual principal
section lifting on an affine cover. This is a low-degree prerequisite
for the native derived comparison, not a definition of H¹. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped AlgebraicGeometry
open BiranII.NativeTwoArmPrincipalQuotientLift BiranII.NativePushforwardEpiBasis

namespace BiranII.NativePushforwardTwoArmExact
universe u v
set_option autoImplicit false
noncomputable section

theorem actual_affine_cover_principal_basis
    {Y : Scheme.{u}} {ι : Type v} (D : ι → Y.Opens)
    (hAff : ∀ i, IsAffineOpen (D i)) (hCov : (⨆ i, D i) = ⊤) :
    Opens.IsBasis (Set.range (fun a : Σ i : ι, Γ(Y,D i) => Y.basicOpen a.2)) := by
  apply Opens.isBasis_iff_nbhd.mpr
  intro V x hx
  have ht : x ∈ (⨆ i, D i) := hCov.symm ▸ Opens.mem_top x
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp ht
  obtain ⟨s,hs,hxs⟩ := (hAff i).exists_basicOpen_le (⟨x,hx⟩ : V) hi
  exact ⟨Y.basicOpen s,⟨⟨i,s⟩,rfl⟩,hxs,hs⟩

theorem actual_native_pushforward_shortExact_of_two_arm_base_cover
    {X Y : Scheme.{u}} [IsIntegral X] (p : X ⟶ Y)
    (S : ShortComplex X.Modules) (hS : S.ShortExact)
    {ι : Type v} (D : ι → Y.Opens)
    (hAff : ∀ i, IsAffineOpen (D i)) (hCov : (⨆ i, D i) = ⊤)
    (hCharts : ∀ i, ∃ U V : X.Opens,
      U ⊔ V = p ⁻¹ᵁ (D i) ∧ IsAffineOpen U ∧ IsAffineOpen V ∧ IsAffineOpen (U ⊓ V) ∧
      Nonempty (SheafOfModules.unit U.toScheme.ringCatSheaf ≅ S.X₁.restrict U.ι) ∧
      Nonempty (SheafOfModules.unit V.toScheme.ringCatSheaf ≅ S.X₁.restrict V.ι) ∧
      Function.Surjective (fun z : Γ(S.X₁,U) × Γ(S.X₁,V) =>
        S.X₁.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op z.1 -
        S.X₁.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op z.2)) :
    (S.map (Scheme.Modules.pushforward p)).ShortExact := by
  let _ : Mono S.f := hS.mono_f
  let _ : Epi S.g := hS.epi_g
  let B : (Σ i : ι, Γ(Y,D i)) → Y.Opens := fun a => Y.basicOpen a.2
  have hB : Opens.IsBasis (Set.range B) := actual_affine_cover_principal_basis D hAff hCov
  have hLift (a : Σ i : ι, Γ(Y,D i)) :
      Function.Surjective (S.g.app (p ⁻¹ᵁ B a)) := by
    obtain ⟨U,V,he,hU,hV,hW,⟨eU⟩,⟨eV⟩,hD⟩ := hCharts a.1
    have hu : U ≤ p ⁻¹ᵁ (D a.1) := (show U ≤ U ⊔ V from le_sup_left).trans he.le
    have hv : V ≤ p ⁻¹ᵁ (D a.1) := (show V ≤ U ⊔ V from le_sup_right).trans he.le
    exact actual_native_two_arm_principal_quotient_lift p (D a.1) a.2 S hS.exact
      U V hu hv he hU hV hW eU eV hD
  let F := Scheme.Modules.pushforward p
  have hEpi : Epi (F.map S.g) :=
    actual_native_pushforward_epi_of_basis_section_lifts p S.g B hB hLift
  have hExact : (S.map F).Exact := hS.exact.map_of_mono_of_preservesKernel F inferInstance inferInstance
  have hMono : Mono (F.map S.f) := inferInstance
  exact ShortComplex.ShortExact.mk' hExact hMono hEpi

end
end BiranII.NativePushforwardTwoArmExact
