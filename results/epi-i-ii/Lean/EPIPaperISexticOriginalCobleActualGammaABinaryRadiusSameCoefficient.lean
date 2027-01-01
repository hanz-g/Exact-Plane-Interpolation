import EPIPaperISexticOriginalCobleActualGammaABinaryPhysicalOpen
import EPIPaperISexticOriginalCobleActualGammaAP20RadiusCoefficient
import EPIPaperISexticOriginalCobleGammaJPowerAxisEquation
import EPIPaperISexticOriginalCobleDVRSecondCentreActualAffinePullbackRead
import EPIActualAffineOpenSpecRingRead

/-! Native coefficient identity on the full actual inverse-image
open of the selected old affine: the old reduced radius pulls to
the very same binary P20/Z^20 coefficient, not a different generator. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite
open EPI.ActualAffineOpenSpecRingRead
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev U₀ (A : D K) := originalCobleDVRSecondAffineOldOpen K (v K) (U K A)
private abbrev C (A : D K) := OriginalCobleDVRSecondCentreAffineRing K (v K) (U K A)
private abbrev B (A : D K) := CommRingCat.of (C K A)
private abbrev j (A : D K) := originalCobleDVRSecondCenterAffineChart K (v K) (U K A)
private abbrev E := originalCobleStrictTransformIsoSource K
private abbrev a := originalCobleActualStrictTransformInclusion K
private abbrev f := (E K).inv ≫ a K
private abbrev g (A : D K) := j K A ≫ (E K).hom
private abbrev V (A : D K) := originalCobleActualGammaABinaryPhysicalOpen K A
private abbrev Z := Proj.basicOpen (grade K) (coordZ K)
private abbrev P := Proj.awayToSection (grade K) (coordZ K) (originalCobleGammaP20_Z_degreeZero K)
private abbrev s (A : D K) := originalCobleDVRActualGammaAFrameUnitSection K A
  (originalCobleDVRActualGammaAFrameNativeRadius K)
private abbrev ρ (A : D K) := originalCobleDVRSecondAffineReduction K (v K) (U K A)
private abbrev q (A : D K) := Ideal.Quotient.mk ((originalCobleDVRSecondCenter K (v K)).ideal (U K A))

theorem original_Coble_actual_GammaA_old_radius_native_binary_coefficient
    (A : D K) (e : C K A ≃+* SrcA K)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom) ≫ j K A = originalCobleGammaConormalAChart K) :
    let hZ := original_Coble_actual_GammaA_binary_physical_open_le_Z K A e he
    (f K).app (U₀ K A).val (ρ K A (s K A)) =
      originalCobleGammaJDegreeOneCoeff K (V K A) (coordZ K) (coordZ_grade K) hZ := by
  let hZ := original_Coble_actual_GammaA_binary_physical_open_le_Z K A e he
  let k := g K A
  let j₀ := originalCobleDVROldToFirst K (v K)
  let j₁ := originalCobleDVRSecondCenterInclusion K (v K)
  let _ : IsOpenImmersion (j K A) := originalCobleDVRSecondCenterAffineChart_isOpenImmersion K (v K) (U K A)
  let _ : IsOpenImmersion k := IsOpenImmersion.comp _ _
  have hR : k.opensRange = V K A := original_Coble_actual_GammaA_binary_physical_open_range K A
  have hV : (⊤ : (Spec (B K A)).Opens) ≤ k ⁻¹ᵁ V K A := by
    intro x _
    exact hR.le (show k x ∈ k.opensRange from Scheme.Hom.mem_opensRange.mpr ⟨x,rfl⟩)
  let b := actualAffineOpenSpecRead k (V K A) hR hV
  have hZ' : (⊤ : (Spec (B K A)).Opens) ≤ k ⁻¹ᵁ Z K := hV.trans (k.preimage_mono hZ)
  have hG : (k ≫ f K) ≫ j₀ = j K A ≫ j₁ := by
    change ((j K A ≫ (E K).hom) ≫ ((E K).inv ≫ a K)) ≫ j₀ = j K A ≫ (a K ≫ j₀)
    calc
      _ = j K A ≫ ((E K).hom ≫ (E K).inv) ≫ a K ≫ j₀ := by simp only [Category.assoc]
      _ = _ := by rw [(E K).hom_inv_id,Category.id_comp]
  have hT : (⊤ : (Spec (B K A)).Opens) ≤ ((k ≫ f K) ≫ j₀) ⁻¹ᵁ (U K A).val := hV
  have hT' : (⊤ : (Spec (B K A)).Opens) ≤ (j K A ≫ j₁) ⁻¹ᵁ (U K A).val :=
    (congrArg (fun p => (⊤ : (Spec (B K A)).Opens) ≤ p ⁻¹ᵁ (U K A).val) hG).mp hT
  have hOld : b ((f K).app (U₀ K A).val (ρ K A (s K A))) = q K A (s K A) := by
    change (Scheme.ΓSpecIso (B K A)).hom (k.appLE (V K A) ⊤ hV
      ((f K).app (U₀ K A).val (j₀.app (U K A).val (s K A)))) = _
    have h₁ := ConcreteCategory.congr_hom
      (Scheme.Hom.comp_appLE k (f K) (U₀ K A).val ⊤ hV) (j₀.app (U K A).val (s K A))
    have h₂ := ConcreteCategory.congr_hom
      (Scheme.Hom.comp_appLE (k ≫ f K) j₀ (U K A).val ⊤ hT) (s K A)
    have h₃ := ConcreteCategory.congr_hom
      (Scheme.Hom.congr_appLE _ hG (U K A).val ⊤ hT hT') (s K A)
    let p := j K A ≫ j₁
    have hp : (⊤ : (Spec (B K A)).Opens) ≤ (p ≫ 𝟙 _) ⁻¹ᵁ (U K A).val := hT'
    have hread := originalCobleDVRSecondCentreActual_affine_pullback_read K (v K) (U K A)
      (𝟙 _) (U K A).val (U K A).property le_rfl hp (s K A)
    have hId : (𝟙 _ : originalCobleDVRFirstGlued K (v K) ⟶ _).appLE (U K A).val (U K A).val le_rfl
        = 𝟙 _ := (Scheme.Hom.appLE_eq_app (𝟙 _)).trans (Scheme.Hom.id_app _)
    rw [hId] at hread
    change q K A (s K A) = (Scheme.ΓSpecIso (B K A)).hom ((p ≫ 𝟙 _).appLE (U K A).val ⊤ hp (s K A)) at hread
    have hId' := ConcreteCategory.congr_hom
      (Scheme.Hom.congr_appLE _ (Category.comp_id p) (U K A).val ⊤ hp hT') (s K A)
    exact (congrArg (Scheme.ΓSpecIso (B K A)).hom (h₁.symm.trans (h₂.symm.trans h₃))).trans
      ((congrArg (Scheme.ΓSpecIso (B K A)).hom hId'.symm).trans hread.symm)
  have hMap : (Proj (grade K)).presheaf.map (homOfLE hZ).op ≫ k.appLE (V K A) ⊤ hV =
      k.appLE (Z K) ⊤ hZ' := k.map_appLE hV (homOfLE hZ).op
  have hP : b (originalCobleGammaJDegreeOneCoeff K (V K A) (coordZ K) (coordZ_grade K) hZ) =
      q K A (s K A) :=
    (congrArg (Scheme.ΓSpecIso (B K A)).hom (ConcreteCategory.congr_hom hMap (P K))).trans
      (original_Coble_actual_GammaA_P20_radius_coefficient K A e he hZ')
  exact b.injective (hOld.trans hP.symm)

end EPIPaperISexticProj.E0AlgebraicSpecialization
