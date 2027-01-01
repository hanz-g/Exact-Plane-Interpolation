/- Adapted from pinned TauCeti ProjectiveSpectrum/TwistingSheaf/TensorProduct (Apache-2.0); use
local bijectivity with the actual multiplication on all degree-one basic opens, no line-bundle
imports. -/
import BiranIINativeSignedProjTensorPresheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Localization
import Mathlib.CategoryTheory.Sites.LocallyBijective

namespace AlgebraicGeometry.Proj.twistingSheaf
open CategoryTheory TopologicalSpace Opposite TensorProduct
open scoped AlgebraicGeometry TensorProduct
set_option autoImplicit false
noncomputable section
universe u
variable {A : Type u} {σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable {𝒜 : ℕ → σ} [GradedRing 𝒜]

variable {ι : Type*} (f : ι → A) (hf : ∀ i, f i ∈ 𝒜 1)
  (hcover : ⨆ i, basicOpen 𝒜 (f i) = ⊤) (m n : ℤ)

include hcover in
/-- If the standard opens `D₊(f i)` cover `Proj A`, every point of an open `U` lies in one of the
opens `U ⊓ D₊(f i)`. -/
private theorem exists_mem_inf_basicOpen {U : (Proj 𝒜).Opens} {x : Proj 𝒜} (hx : x ∈ U) :
    ∃ i, x ∈ U ⊓ basicOpen 𝒜 (f i) := by
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hcover.ge (Set.mem_univ x))
  exact ⟨i, hx, hi⟩

include hf hcover

/-- Multiplication of sections is locally surjective on tensor products of sections. -/
private theorem isLocallySurjective_tensorPresheafHom :
    Presheaf.IsLocallySurjective (Opens.grothendieckTopology (Proj 𝒜))
      ((PresheafOfModules.toPresheaf (Proj 𝒜).ringCatSheaf.obj).map
        (nativeSignedTensorPresheafHom 𝒜 m n)) where
  imageSieve_mem {U} s x hx := by
    obtain ⟨i, hxV⟩ := exists_mem_inf_basicOpen f hcover hx
    obtain ⟨w, hw⟩ := (actual_native_signed_chart_tensor_lift_bijective m n (hf i)
      (inf_le_right : U ⊓ basicOpen 𝒜 (f i) ≤ _)).2
      ((twistingSheaf 𝒜 (m + n)).presheaf.map (homOfLE inf_le_left).op s)
    exact ⟨_, homOfLE inf_le_left, ⟨w, (actual_native_signed_tensor_presheaf_hom_app_apply 𝒜 m n _ w).trans hw⟩, hxV⟩

/-- Multiplication of sections is locally injective on tensor products of sections. -/
private theorem isLocallyInjective_tensorPresheafHom :
    Presheaf.IsLocallyInjective (Opens.grothendieckTopology (Proj 𝒜))
      ((PresheafOfModules.toPresheaf (Proj 𝒜).ringCatSheaf.obj).map
        (nativeSignedTensorPresheafHom 𝒜 m n)) where
  equalizerSieve_mem {U} z z' h x hx := by
    obtain ⟨i, hxV⟩ := exists_mem_inf_basicOpen f hcover hx
    refine ⟨_, homOfLE inf_le_left, (actual_native_signed_chart_tensor_lift_bijective m n (hf i)
      (inf_le_right : U.unop ⊓ basicOpen 𝒜 (f i) ≤ _)).1 ?_, hxV⟩
    refine (actual_native_signed_tensor_presheaf_hom_app_apply 𝒜 m n _ _).symm.trans
      (Eq.trans ?_ (actual_native_signed_tensor_presheaf_hom_app_apply 𝒜 m n _ _))
    exact (PresheafOfModules.naturality_apply (nativeSignedTensorPresheafHom 𝒜 m n)
        (homOfLE inf_le_left).op z).trans
      ((congrArg ((twistingSheaf 𝒜 (m + n)).val.map (homOfLE inf_le_left).op) h).trans
        (PresheafOfModules.naturality_apply (nativeSignedTensorPresheafHom 𝒜 m n)
          (homOfLE inf_le_left).op z').symm)

/-- Sheafification of multiplication is an isomorphism, since multiplication is locally
bijective. -/
private theorem isIso_sheafification_map_tensorPresheafHom :
    IsIso ((PresheafOfModules.sheafification (R := (Proj 𝒜).ringCatSheaf)
      (𝟙 (Proj 𝒜).ringCatSheaf.obj)).map (nativeSignedTensorPresheafHom 𝒜 m n)) := by
  have := isLocallySurjective_tensorPresheafHom f hf hcover m n
  have := isLocallyInjective_tensorPresheafHom f hf hcover m n
  -- Mathlib identifies local bijectivity with the inverse image of isomorphisms under
  -- sheafification; the two sides have different categorical wrappers.
  change ((MorphismProperty.isomorphisms _).inverseImage
    (PresheafOfModules.sheafification (R := (Proj 𝒜).ringCatSheaf)
      (𝟙 (Proj 𝒜).ringCatSheaf.obj))) (nativeSignedTensorPresheafHom 𝒜 m n)
  rw [← PresheafOfModules.inverseImage_W_toPresheaf_eq_inverseImage_isomorphisms]
  exact (Opens.grothendieckTopology (Proj 𝒜)).W_of_isLocallyBijective _

/-- **Multiplication identifies `𝒪(m) ⊗ 𝒪(n)` with `𝒪(m + n)`** when the standard opens of
degree-one elements cover `Proj A`. -/
def nativeSignedProjTensorIso :
    TauCeti.SheafOfModules.tensorProduct (Proj 𝒜).sheaf (twistingSheaf 𝒜 m)
      (twistingSheaf 𝒜 n) ≅ twistingSheaf 𝒜 (m + n) :=
  TauCeti.SheafOfModules.tensorProductIso (Proj 𝒜).sheaf _ _ ≪≫
    @asIso _ _ _ _ _ (isIso_sheafification_map_tensorPresheafHom f hf hcover m n) ≪≫
    TauCeti.SheafOfModules.sheafificationIso (Proj 𝒜).ringCatSheaf _

/-- The forward isomorphism is sheafified multiplication of sections. -/
theorem nativeSignedProjTensorIso_hom :
    (nativeSignedProjTensorIso f hf hcover m n).hom =
      (TauCeti.SheafOfModules.tensorProductIso (Proj 𝒜).sheaf _ _).hom ≫
        (PresheafOfModules.sheafification (R := (Proj 𝒜).ringCatSheaf)
          (𝟙 (Proj 𝒜).ringCatSheaf.obj)).map (nativeSignedTensorPresheafHom 𝒜 m n) ≫
        (TauCeti.SheafOfModules.sheafificationIso (Proj 𝒜).ringCatSheaf _).hom :=
  (rfl)


end
end AlgebraicGeometry.Proj.twistingSheaf
