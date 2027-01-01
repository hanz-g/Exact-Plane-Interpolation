import EPIPaperISexticOriginalCobleDVRActualGammaAFrameCoeffScalar
import EPIPaperISexticOriginalCobleGammaP20AStructuralReadback

/-! The exact open on binary Γ lying above the selected physical old
affine is the image of that same actual centre quotient chart. Its
image is contained in D(Z) by the original Γ_A factorization. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra originalCobleDVRSecondCenterAffineChart_isOpenImmersion originalCobleGammaConormalAChart_isOpenImmersion
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev U₀ (A : D K) := originalCobleDVRSecondAffineOldOpen K (v K) (U K A)
private abbrev C (A : D K) := OriginalCobleDVRSecondCentreAffineRing K (v K) (U K A)
private abbrev j (A : D K) := originalCobleDVRSecondCenterAffineChart K (v K) (U K A)
private abbrev E := originalCobleStrictTransformIsoSource K
private abbrev a := originalCobleActualStrictTransformInclusion K
private abbrev f := (E K).inv ≫ a K
private abbrev g (A : D K) := j K A ≫ (E K).hom
abbrev originalCobleActualGammaABinaryPhysicalOpen (A : D K) : (Proj (grade K)).Opens :=
  f K ⁻¹ᵁ (U₀ K A).val

theorem original_Coble_actual_GammaA_binary_physical_open_range (A : D K) :
    (g K A).opensRange = originalCobleActualGammaABinaryPhysicalOpen K A := by
  let w := j K A
  let p := (E K).hom
  let p' := (E K).inv
  let V := originalCobleActualGammaABinaryPhysicalOpen K A
  let c := originalCobleDVRSecondCenterInclusion K (v K)
  let s := originalCobleDVROldToFirst K (v K)
  let _ : IsOpenImmersion w := originalCobleDVRSecondCenterAffineChart_isOpenImmersion K (v K) (U K A)
  let _ : IsOpenImmersion p := inferInstance
  have h₀ : w.opensRange = c ⁻¹ᵁ (U K A).val :=
    Opens.ext (originalCobleDVRSecondCenterAffineChart_range K (v K) (U K A))
  have h₁ : p ⁻¹ᵁ V = w.opensRange := by
    calc
      _ = (p ≫ p' ≫ a K) ⁻¹ᵁ (U₀ K A).val :=
        Scheme.Hom.comp_preimage p (p' ≫ a K) (U₀ K A).val |>.symm
      _ = (a K) ⁻¹ᵁ (U₀ K A).val := by rw [← Category.assoc, (E K).hom_inv_id, Category.id_comp]
      _ = c ⁻¹ᵁ (U K A).val := (Scheme.Hom.comp_preimage (a K) s (U K A).val).symm
      _ = _ := h₀.symm
  have hp : p.opensRange = ⊤ := Scheme.Hom.opensRange_of_isIso p
  calc
    _ = p ''ᵁ w.opensRange := Scheme.Hom.opensRange_comp w p
    _ = p ''ᵁ (p ⁻¹ᵁ V) := congrArg (fun W : (OriginalCobleActualStrictTransform K).Opens => p ''ᵁ W) h₁.symm
    _ = p.opensRange ⊓ V := p.image_preimage_eq_opensRange_inf V
    _ = V := by rw [hp, top_inf_eq]

theorem original_Coble_actual_GammaA_binary_physical_open_le_Z
    (A : D K) (e : C K A ≃+* SrcA K)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom) ≫ j K A = originalCobleGammaConormalAChart K) :
    originalCobleActualGammaABinaryPhysicalOpen K A ≤ Proj.basicOpen (grade K) (coordZ K) := by
  let k : Spec (CommRingCat.of (SrcA K)) ⟶ Spec (CommRingCat.of (C K A)) :=
    (Scheme.Spec.mapIso e.toCommRingCatIso.op).hom
  let _ : IsIso k := by dsimp only [k]; infer_instance
  let _ : IsOpenImmersion (j K A) := originalCobleDVRSecondCenterAffineChart_isOpenImmersion K (v K) (U K A)
  let _ : IsOpenImmersion (g K A) := IsOpenImmersion.comp _ _
  have he' : k ≫ j K A = originalCobleGammaConormalAChart K := by
    change Spec.map (CommRingCat.ofHom e.toRingHom) ≫ j K A = originalCobleGammaConormalAChart K
    exact he
  have hk : k ≫ g K A = originalGammaAtoBinary K := by
    change k ≫ (j K A ≫ (E K).hom) = originalCobleGammaConormalAChart K ≫ (E K).hom
    calc
      _ = (k ≫ j K A) ≫ (E K).hom := (Category.assoc k (j K A) (E K).hom).symm
      _ = _ := congrArg (fun z : Spec (CommRingCat.of (SrcA K)) ⟶ OriginalCobleActualStrictTransform K =>
        z ≫ (E K).hom) he'
  have hkr : (k ≫ g K A).opensRange = (originalGammaAtoBinary K).opensRange :=
    Opens.ext (congrArg (fun z : Spec (CommRingCat.of (SrcA K)) ⟶ Proj (grade K) => Set.range z) hk)
  have hr : (g K A).opensRange = (originalGammaAtoBinary K).opensRange :=
    (Scheme.Hom.opensRange_comp_of_isIso k (g K A)).symm.trans hkr
  rw [← original_Coble_actual_GammaA_binary_physical_open_range K A,hr]
  intro x hx
  obtain ⟨y,rfl⟩ := Scheme.Hom.mem_opensRange.mp hx
  exact original_Coble_Gamma_A_maps_into_binary_Z K (Opens.mem_top y)

end EPIPaperISexticProj.E0AlgebraicSpecialization
