import EPIActualNativeTwoGeneratedReesStructureAcyclic
import BiranIINativeSelectedReesPrincipalChart
import BiranIISecondReesPhysicalCutCoverCore
import TauCeti.AlgebraicGeometry.Cohomology.OpenImmersion
import TauCeti.AlgebraicGeometry.Cohomology.Affine

/-! Positive structure cohomology on the actual principal refinements
of an off-center plus marked two-generator Rees atlas. Every inverse
image is the actual pullback open along the given projection p.
The earlier strict localized Rees Cartesian chart and the new strict
two-generator derived vanishing avoid reconstructing any affine Rees
cohomology or marked geometry. -/
namespace EPI.NativeTwoGeneratedReesStructureAcyclic
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace reesAlgebra
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeSelectedReesPrincipalChart BiranII.NativeFlatReesCanonicalProjection
open BiranII.SecondReesPhysicalCutCoverCore
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u w
private abbrev O (T : Scheme.{u}) : T.Modules := SheafOfModules.unit T.ringCatSheaf

private theorem actual_native_open_unit_positive_zero
    {X Z : Scheme.{u}} (j : Z ⟶ X) [IsOpenImmersion j] (D : X.Opens)
    (hD : j.opensRange = D) (n : ℕ) (hZ : Subsingleton (Cohomology (O Z) n)) :
    Subsingleton (cohomologyOn (O X) n D) := by
  have hN : Subsingleton (Cohomology ((O X).restrict j) n) :=
    (Scheme.Modules.subsingleton_cohomology_congr (Scheme.Modules.restrictUnitIso j) n).mpr hZ
  let _ : Subsingleton (Cohomology ((O X).restrict j) n) := hN
  have h : Subsingleton (cohomologyOn (O X) n j.opensRange) :=
    (cohomologyOnOpensRangeIso j (O X) n).addCommGroupIsoToAddEquiv.toEquiv.subsingleton
  exact hD ▸ h

private theorem actual_native_off_center_affine_preimage_positive_zero
    {X Y : Scheme.{u}} (p : X ⟶ Y) (W : Y.Opens) (off : W.toScheme ⟶ X)
    (H : IsPullback (𝟙 W.toScheme) off W.ι p)
    (V : Y.affineOpens) (hV : V.val ≤ W) (n : ℕ) :
    Subsingleton (cohomologyOn (O X) (n+1) (p ⁻¹ᵁ V.val)) := by
  let _ : IsOpenImmersion off :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) H
      (inferInstanceAs (IsOpenImmersion W.ι))
  let k : V.val.toScheme ⟶ W.toScheme := Y.homOfLE hV
  let j : V.val.toScheme ⟶ X := k ≫ off
  let _ : IsOpenImmersion j := inferInstance
  have h₀ : IsPullback (𝟙 V.val.toScheme) k k (𝟙 W.toScheme) := IsPullback.of_id_fst
  have hJ : IsPullback (𝟙 V.val.toScheme) j V.val.ι p := by
    have hp := h₀.paste_vert H
    have hk : k ≫ W.ι = V.val.ι := Scheme.homOfLE_ι Y hV
    simpa only [hk] using hp
  have hR : Set.range j = (p ⁻¹ᵁ V.val : Set ↥X) := by
    change Set.range j = p ⁻¹' (V.val : Set ↥Y)
    simpa only [V.val.range_ι] using physical_cut_chart_range hJ.flip
  have hD : j.opensRange = p ⁻¹ᵁ V.val :=
    TopologicalSpace.Opens.ext ((Scheme.Hom.coe_opensRange j).trans hR)
  let _ : IsAffine V.val.toScheme := V.property
  let _ : (O V.val.toScheme).IsQuasicoherent :=
    TauCeti.AlgebraicGeometry.isQuasicoherent_structureSheaf V.val.toScheme
  exact actual_native_open_unit_positive_zero j _ hD (n+1)
    (subsingleton_cohomology_succ_of_isAffine (O V.val.toScheme) n)

theorem actual_native_two_generated_marked_principal_preimage_positive_zero
    {X Y : Scheme.{u}} (p : X ⟶ Y) {A : Type u} [CommRing A]
    (J : Ideal A) {a b : A} (ha : a ∈ J) (hb : b ∈ J)
    (hJ : Ideal.span ({a,b} : Set A) = J)
    (u : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion u]
    (l : Proj (grade J) ⟶ X) [IsOpenImmersion l]
    (H : IsPullback (Proj.toSpecCoeff (grade J)) l u p) (g : A) (n : ℕ) :
    Subsingleton (cohomologyOn (O X) (n+1) (p ⁻¹ᵁ (u ''ᵁ PrimeSpectrum.basicOpen g))) := by
  let B := Localization.Away g
  let f₀ : A →+* B := algebraMap A B
  let _ : Module.Flat A B := inferInstance
  let JB := J.map f₀
  let f : Proj (grade JB) ⟶ Proj (grade J) :=
    Proj.map (nativeFlatReesScalarGradedMap (S := B) J)
      (nativeFlatReesScalarGradedIrrelevant (S := B) J)
  let j := f ≫ l
  let D := u ''ᵁ PrimeSpectrum.basicOpen g
  obtain ⟨_hAff,_hChart,hOpen,hR⟩ := actual_native_selected_rees_principal_chart p J u l H g
  let _ : IsOpenImmersion j := hOpen
  have hD : j.opensRange = p ⁻¹ᵁ D :=
    TopologicalSpace.Opens.ext ((Scheme.Hom.coe_opensRange j).trans hR)
  have hJB : Ideal.span ({f₀ a,f₀ b} : Set B) = JB := by
    change _ = J.map f₀
    rw [← hJ,Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
  have hZ := actual_native_two_generated_rees_structure_positive_zero JB
    (Ideal.mem_map_of_mem f₀ ha) (Ideal.mem_map_of_mem f₀ hb) hJB (n+1) (Nat.succ_pos n)
  exact actual_native_open_unit_positive_zero j (p ⁻¹ᵁ D) hD (n+1) hZ

/-- The actual basis on the specified target consists exactly of the
affine off-center subopens and the principal refinements of the same
marked chart arrows. All positive cohomology of the actual structure
module on every inverse-image member vanishes. -/
theorem actual_native_two_generated_marked_structure_acyclic_basis
    {X Y : Scheme.{u}} (p : X ⟶ Y) (W : Y.Opens) (off : W.toScheme ⟶ X)
    (Hoff : IsPullback (𝟙 W.toScheme) off W.ι p)
    {ι : Type w} (A : ι → CommRingCat.{u}) (J : ∀ i, Ideal (A i))
    (a b : ∀ i, A i) (ha : ∀ i, a i ∈ J i) (hb : ∀ i, b i ∈ J i)
    (hJ : ∀ i, Ideal.span ({a i,b i} : Set (A i)) = J i)
    (u : ∀ i, Spec (A i) ⟶ Y) [∀ i, IsOpenImmersion (u i)]
    (l : ∀ i, Proj (grade (J i)) ⟶ X) [∀ i, IsOpenImmersion (l i)]
    (H : ∀ i, IsPullback (Proj.toSpecCoeff (grade (J i))) (l i) (u i) p)
    (hCov : W ⊔ (⨆ i, (u i).opensRange) = ⊤) :
    let B := Sum {V : Y.affineOpens // V.val ≤ W} (Σ i : ι, A i)
    let E : B → Y.Opens := fun b => match b with
      | Sum.inl V => V.val.val
      | Sum.inr ⟨i,g⟩ => u i ''ᵁ PrimeSpectrum.basicOpen g
    Opens.IsBasis (Set.range E) ∧
      ∀ b n, Subsingleton (cohomologyOn (O X) (n+1) (p ⁻¹ᵁ E b)) := by
  intro B E
  have hBasis : Opens.IsBasis (Set.range E) := by
    apply Opens.isBasis_iff_nbhd.mpr
    intro T y hy
    have hC : y ∈ W ⊔ (⨆ i, (u i).opensRange) := hCov.symm ▸ Opens.mem_top y
    rcases Opens.mem_sup.mp hC with hW | hM
    · obtain ⟨V,hV,hyV,hVT⟩ := exists_isAffineOpen_mem_and_subset
        (show y ∈ T ⊓ W from ⟨hy,hW⟩)
      refine ⟨V,⟨Sum.inl ⟨⟨V,hV⟩,hVT.trans inf_le_right⟩,rfl⟩,hyV,hVT.trans inf_le_left⟩
    · obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hM
      obtain ⟨z,rfl⟩ := Scheme.Hom.mem_opensRange.mp hi
      have hz : z ∈ (u i) ⁻¹ᵁ T := hy
      obtain ⟨_,⟨g,rfl⟩,hg,hgT⟩ :=
        (Opens.isBasis_iff_nbhd.mp (PrimeSpectrum.isBasis_basic_opens (R := A i))) hz
      let V := (u i) ''ᵁ PrimeSpectrum.basicOpen g
      refine ⟨V,⟨Sum.inr ⟨i,g⟩,rfl⟩,((u i).apply_mem_image_iff).mpr hg,?_⟩
      rintro t ⟨z',hz',rfl⟩
      exact hgT hz'
  refine ⟨hBasis,?_⟩
  intro b n
  cases b with
  | inl V => exact actual_native_off_center_affine_preimage_positive_zero p W off Hoff V.val V.property n
  | inr t =>
    exact actual_native_two_generated_marked_principal_preimage_positive_zero p (J t.1)
      (ha t.1) (hb t.1) (hJ t.1) (u t.1) (l t.1) (H t.1) t.2 n

end
end EPI.NativeTwoGeneratedReesStructureAcyclic
