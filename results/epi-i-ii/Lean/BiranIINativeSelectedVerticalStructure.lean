import BiranIINativeIdealDirectImage
import BiranIINativeSelectedReesPrincipalStructure

/-! Actual structure direct image on the genuine selected vertical
blowup, from the exact original off-center identity and marked charts.
Principal refinements of the actual marked open prove the comparison
on a genuine basis of the target topology. -/
namespace BiranII.NativeSelectedVerticalStructure
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace reesAlgebra
open AlgebraicGeometry.Scheme.Modules EPIPaperI.CriticalNativeUnitPullbackStructural
open BiranII.NativeIdealDirectImage BiranII.NativeStructureAppCartesianOpen
open BiranII.NativeSelectedReesPrincipalStructure
open scoped AlgebraicGeometry nonZeroDivisors
set_option autoImplicit false
noncomputable section
universe u v


private theorem actual_native_off_center_structure
    {X Y : Scheme.{u}} (p : X ⟶ Y) (W : Y.Opens) (off : W.toScheme ⟶ X)
    (H : IsPullback (𝟙 W.toScheme) off W.ι p) (V : Y.Opens) (hV : V ≤ W) :
    IsIso (p.app V) := by
  let _ : IsOpenImmersion off :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) H
      (inferInstanceAs (IsOpenImmersion W.ι))
  let k : V.toScheme ⟶ W.toScheme := Y.homOfLE hV
  let j : V.toScheme ⟶ X := k ≫ off
  let _ : IsOpenImmersion j := inferInstance
  have h₀ : IsPullback (𝟙 V.toScheme) k k (𝟙 W.toScheme) := IsPullback.of_id_fst
  have HS : IsPullback (𝟙 V.toScheme) j V.ι p := by
    have hp := h₀.paste_vert H
    have hk : k ≫ W.ι = V.ι := Scheme.homOfLE_ι Y hV
    simpa only [hk] using hp
  exact actual_structure_app_of_native_open_chart p (𝟙 V.toScheme) V.ι j HS V
    (Scheme.Opens.opensRange_ι V) (by rw [Scheme.Hom.id_appTop]; infer_instance)

private theorem actual_native_structure_iso_of_basis
    {X Y : Scheme.{u}} (p : X ⟶ Y)
    (hAt : ∀ (U : Y.Opens) (y : Y), y ∈ U →
      ∃ V : Y.Opens, y ∈ V ∧ V ≤ U ∧ IsIso (p.app V)) :
    IsIso (nativeStructureDirectImage p) := by
  let η := nativeStructureDirectImage p
  let B : {U : Y.Opens // IsIso (p.app U)} → Y.Opens := Subtype.val
  have hB : Opens.IsBasis (Set.range B) := by
    apply Opens.isBasis_iff_nbhd.mpr
    intro U y hy
    obtain ⟨V,hyV,hVU,hIso⟩ := hAt U y hy
    exact ⟨V,⟨⟨V,hIso⟩,rfl⟩,hyV,hVU⟩
  let M := nativeUnit Y
  let N := (pushforward p).obj (nativeUnit X)
  have hIso (z : {U : Y.Opens // IsIso (p.app U)}) : IsIso (η.app (B z)) := by
    let _ : IsIso (p.app z.val) := z.property
    exact (ConcreteCategory.isIso_iff_bijective _).mpr
      ((funext (actual_native_structure_direct_image_app p z.val)).symm ▸
        ConcreteCategory.bijective_of_isIso (p.app z.val))
  let ψ : (⟨M.presheaf,M.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat.{u} Y) ⟶
      ⟨N.presheaf,N.isSheaf⟩ := ObjectProperty.homMk η.mapPresheaf
  have : IsIso ψ := TopCat.Sheaf.isIso_iff_isIso_basis hB hIso
  have : IsIso ((TopCat.Sheaf.forget _ _).map ψ) := Functor.map_isIso _ _
  exact Scheme.Modules.Hom.isIso_iff_isIso_app.2 fun U =>
    NatIso.isIso_app_of_isIso ((TopCat.Sheaf.forget _ _).map ψ) (op U)

theorem actual_native_selected_vertical_structure
    {X Y : Scheme.{u}} (p : X ⟶ Y)
    (W : Y.Opens) (off : W.toScheme ⟶ X)
    (HO : IsPullback (𝟙 W.toScheme) off W.ι p)
    {ι : Type v} (A : ι → CommRingCat.{u}) (J : ∀ i, Ideal (A i))
    (a b : ∀ i, A i) (ha : ∀ i, a i ∈ J i) (hb : ∀ i, b i ∈ J i)
    (hJ : ∀ i, Ideal.span ({a i,b i} : Set (A i)) = J i)
    (ha0 : ∀ i, a i ∈ (A i)⁰) (hb0 : ∀ i, b i ∈ (A i)⁰)
    (hbar : ∀ i, Ideal.Quotient.mk (Ideal.span ({a i} : Set (A i))) (b i) ∈
      (A i ⧸ Ideal.span ({a i} : Set (A i)))⁰)
    (u : ∀ i, Spec (A i) ⟶ Y) [∀ i, IsOpenImmersion (u i)]
    (l : ∀ i, Proj (grade (J i)) ⟶ X) [∀ i, IsOpenImmersion (l i)]
    (H : ∀ i, IsPullback (Proj.toSpecCoeff (grade (J i))) (l i) (u i) p)
    (hCov : W ⊔ (⨆ i, (u i).opensRange) = ⊤) :
    IsIso (nativeStructureDirectImage p) := by
  apply actual_native_structure_iso_of_basis p
  intro U y hy
  have hyC : y ∈ W ⊔ (⨆ i, (u i).opensRange) := hCov.symm ▸ Opens.mem_top y
  rcases Opens.mem_sup.mp hyC with hW | hM
  · exact ⟨U ⊓ W,⟨hy,hW⟩,inf_le_left,
      actual_native_off_center_structure p W off HO (U ⊓ W) inf_le_right⟩
  · obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hM
    obtain ⟨z,rfl⟩ := Scheme.Hom.mem_opensRange.mp hi
    have hz : z ∈ (u i) ⁻¹ᵁ U := hy
    obtain ⟨_,⟨g,rfl⟩,hg,hgU⟩ :=
      (Opens.isBasis_iff_nbhd.mp (PrimeSpectrum.isBasis_basic_opens (R := A i))) hz
    let V : Y.Opens := (u i) ''ᵁ PrimeSpectrum.basicOpen g
    have hV : (u i) z ∈ V := ((u i).apply_mem_image_iff).mpr hg
    have hVU : V ≤ U := by
      intro w hw
      obtain ⟨z',hz',rfl⟩ := hw
      exact hgU hz'
    exact ⟨V,hV,hVU,actual_native_selected_rees_principal_structure p (J i)
      (ha i) (hb i) (hJ i) (ha0 i) (hb0 i) (hbar i) (u i) (l i) (H i) g⟩

end
end BiranII.NativeSelectedVerticalStructure
