import EPIPaperISexticOriginalCobleDVRSecondCentreActualAffinePullbackRead
import EPIPaperISexticOriginalCobleDVRPlaneActualRatioCut
import EPIPaperISexticOriginalCobleDVRFirstGammaAxisPlaneReadback
import EPIPaperISexticOriginalCobleDVRFirstAffineSexticOverlap
import EPIPaperISexticOriginalCobleActualGammaBinaryAxisRatio

/-! The true relative plane ratio, restricted to the true second centre
of the original first family, equals the actual normalized binary
source form ratio. This is the mixed overlap coefficient: no rational
field comparison or arbitrary plane chart map enters. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev S := Proj (grade K)
private abbrev D (U : (Y K v).affineOpens) := OriginalCobleDVRSecondCentreAffineRing K v U
private abbrev J (U : (Y K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev π := originalCobleDVRFirstProjection K v
private abbrev g := originalCobleActualStrictTransformInclusion K
private abbrev h := (originalCobleStrictTransformIsoSource K).hom
private abbrev j := originalCobleDVRSecondCenterAffineChart K v
private abbrev f (U : (Y K v).affineOpens) := originalCobleDVRSecondAxisNativeToBinary K v U
private abbrev ν := literalSexticOriginalToPlane K
private abbrev c := originalCobleDVRPlaneCut K
private abbrev R := originalCobleDVRPlaneGrading K
private abbrev X (i : Fin 3) : MvPolynomial (Fin 3) (PowerSeries K) := MvPolynomial.X i
private abbrev B (i : Fin 3) := Proj.basicOpen (R K) (X K i)
private abbrev F (i : Fin 3) := literalGammaSourceOpen K i
private abbrev B₀ (i : Fin 3) := literalGammaPlaneOpen K i
private abbrev d (i : Fin 3) := Proj.basicOpen (planeGrade K) ((originalCobleDVRPlaneGradedCut K) (X K i))
private abbrev m (U : (Y K v).affineOpens) :=
  (j K v U ≫ originalCobleDVRSecondCenterInclusion K v) ≫ π K v

theorem originalCobleDVRSecondCentre_actual_plane_map_over_binary (U : (Y K v).affineOpens) :
    m K v U = (f K v U ≫ ν K) ≫ c K := by
  let j₀ := originalCobleDVROldToFirst K v
  let p₀ := originalCobleGluedOldProjection K
  let Q := literalSexticOriginalQuotientToPlane K
  have h₀ : h K ≫ ν K = g K ≫ p₀ :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (fun z => z ≫ Q) (originalCobleStrictTransformIsoSource_over_curve K)).trans
        (originalCobleActualStrictTransformToCurve_over_plane K))
  have hi : originalCobleDVRSecondCenterInclusion K v ≫ π K v = (h K ≫ ν K) ≫ c K := by
    change (g K ≫ j₀) ≫ π K v = _
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun z => g K ≫ z) (originalCobleDVROldToFirst_over_plane K v)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (fun z => z ≫ c K) h₀.symm)))
  change (j K v U ≫ originalCobleDVRSecondCenterInclusion K v) ≫ π K v =
    ((j K v U ≫ h K) ≫ ν K) ≫ c K
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun z => j K v U ≫ z) hi).trans
      (by simp only [Category.assoc]))

theorem originalCobleDVRSecondCentre_actual_plane_ratio_read
    (U : (Y K v).affineOpens) (i l : Fin 3) (hU : U.val≤(π K v) ⁻¹ᵁ B K i)
    (W : (S K).Opens) (hW : ⊤ ≤ (f K v U) ⁻¹ᵁ W) (hWi : W ≤ F K i) :
    let S₀ := Proj.awayToSection (R K) (X K i) (originalCobleDVRPlaneActualCoordinateRatio K i l)
    let S₁ := Proj.awayToSection (grade K) (forms K i) (formRatio K i l)
    Ideal.Quotient.mk (J K v U) ((π K v).appLE (B K i) U.val hU S₀) =
      originalCobleDVRSecondAxisNativeRead K v U W hW ((S K).presheaf.map (homOfLE hWi).op S₁) := by
  let T := Spec (CommRingCat.of (D K v U))
  let e := Scheme.ΓSpecIso (CommRingCat.of (D K v U))
  let a := f K v U
  let b := a ≫ ν K
  let t := m K v U
  let s₀ := Proj.awayToSection (R K) (X K i) (originalCobleDVRPlaneActualCoordinateRatio K i l)
  let s₁ := Proj.awayToSection (grade K) (forms K i) (formRatio K i l)
  let sOld := Proj.awayToSection (planeGrade K) (planeY K i) (literalTargetRatio K i l)
  let sCut := Proj.awayToSection (planeGrade K) ((originalCobleDVRPlaneGradedCut K) (X K i))
    (originalCobleDVRPlaneOldRatioAfterExactCut K i l)
  have hF : (⊤ : T.Opens) ≤ a⁻¹ᵁ F K i := hW.trans (a.preimage_mono hWi)
  have hS := literalGamma_sourceChart_le_planePreimage K i
  have hO : (⊤ : T.Opens) ≤ b⁻¹ᵁ B₀ K i :=
    (hF.trans (a.preimage_mono hS)).trans (Scheme.Hom.comp_preimage a (ν K) (B₀ K i)).ge
  have hd : d K i=B₀ K i :=
    congrArg (Proj.basicOpen (planeGrade K)) (originalCobleDVRPlaneGradedCut_coordinate K i)
  have hCut : (⊤ : T.Opens) ≤ b⁻¹ᵁ d K i :=
    (congrArg (fun V : (Proj (planeGrade K)).Opens => (⊤ : T.Opens) ≤ b⁻¹ᵁ V) hd).mpr hO
  let hc : d K i≤(c K) ⁻¹ᵁ B K i := le_rfl
  have hbc : (⊤ : T.Opens) ≤ (b ≫ c K) ⁻¹ᵁ B K i :=
    (hCut.trans (b.preimage_mono hc)).trans (Scheme.Hom.comp_preimage b (c K) (B K i)).ge
  have ht : t=b ≫ c K := originalCobleDVRSecondCentre_actual_plane_map_over_binary K v U
  have hT : (⊤ : T.Opens) ≤ t⁻¹ᵁ B K i :=
    (congrArg (fun k : T ⟶ originalCobleDVRPlane K => (⊤ : T.Opens) ≤ k⁻¹ᵁ B K i) ht).mpr hbc
  have hA : IsAffineOpen (B K i) := Proj.isAffineOpen_basicOpen (R K) (X K i)
    (MvPolynomial.isHomogeneous_X _ _) Nat.zero_lt_one
  have hq := originalCobleDVRSecondCentreActual_affine_pullback_read K v U (π K v)
    (B K i) hA hU hT s₀
  have h₀ : t.appLE (B K i) ⊤ hT s₀ =
      b.appLE (d K i) ⊤ hCut ((c K).appLE (B K i) (d K i) hc s₀) :=
    (ConcreteCategory.congr_hom (Scheme.Hom.congr_appLE _ ht (B K i) ⊤ hT hbc) s₀).trans
      (ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE b (c K) (B K i) (d K i) ⊤ hc hCut) s₀).symm
  have h₁ : (c K).appLE (B K i) (d K i) hc s₀=sCut :=
    originalCobleDVRPlaneGradedCut_ratio_actual_sections K i l
  have h₂ : b.appLE (d K i) ⊤ hCut sCut=b.appLE (B₀ K i) ⊤ hO sOld :=
    originalCobleDVRPlaneOldRatioAfterExactCut_identifies_original_ratio K i l b ⊤ hCut hO
  have h₃ : b.appLE (B₀ K i) ⊤ hO sOld =
      a.appLE (F K i) ⊤ hF ((ν K).appLE (B₀ K i) (F K i) hS sOld) :=
    (ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE a (ν K) (B₀ K i) (F K i) ⊤ hS hF) sOld).symm
  have h₄ : (ν K).appLE (B₀ K i) (F K i) hS sOld=s₁ := by
    simpa only [pow_one] using literalGamma_plane_actual_section_ratio_power K i l 1
  have h₅ : a.appLE (F K i) ⊤ hF s₁ =
      a.appLE W ⊤ hW ((S K).presheaf.map (homOfLE hWi).op s₁) :=
    (ConcreteCategory.congr_hom (a.map_appLE hW (homOfLE hWi).op) s₁).symm
  exact hq.trans (congrArg e.hom (h₀.trans ((congrArg (b.appLE (d K i) ⊤ hCut) h₁).trans
    (h₂.trans (h₃.trans ((congrArg (a.appLE (F K i) ⊤ hF) h₄).trans h₅))))))


theorem originalCobleDVRSecondCentre_actual_plane_ratio_axis_scalar
    (U : (Y K v).affineOpens) (b : Fin 2) (i l : Fin 3)
    (V : (originalCobleDVRPlane K).Opens) (hi : V ≤ B K i) (hU : U.val≤(π K v) ⁻¹ᵁ V)
    (W : (S K).Opens) (hW : ⊤ ≤ (f K v U) ⁻¹ᵁ W)
    (hB : W≤Proj.basicOpen (grade K) (MvPolynomial.X b)) (hWi : W ≤ F K i) :
    let σ := originalCobleDVRSecondAxisNativeRead K v U W hW
    let A := originalCobleGammaBinaryHomogeneousCoeff K b 6 (forms K l) (forms_grade K l) W hB
    let B₀ := originalCobleGammaBinaryHomogeneousCoeff K b 6 (forms K i) (forms_grade K i) W hB
    let r := originalCobleDVRFirstAffineFixedSexticRatio K v l i U V hi hU
    σ B₀ * Ideal.Quotient.mk (J K v U) r = σ A := by
  let σ := originalCobleDVRSecondAxisNativeRead K v U W hW
  let A := originalCobleGammaBinaryHomogeneousCoeff K b 6 (forms K l) (forms_grade K l) W hB
  let B₀ := originalCobleGammaBinaryHomogeneousCoeff K b 6 (forms K i) (forms_grade K i) W hB
  let r := originalCobleDVRFirstAffineFixedSexticRatio K v l i U V hi hU
  let r' := originalCobleGammaSourceFormRatioOnSubopen K i l W hWi
  let q := Ideal.Quotient.mk (J K v U)
  let s₀ := Proj.awayToSection (R K) (X K i) (originalCobleDVRPlaneActualCoordinateRatio K i l)
  let hU' : U.val≤(π K v) ⁻¹ᵁ B K i := hU.trans ((π K v).preimage_mono hi)
  have he : r=(π K v).appLE (B K i) U.val hU' s₀ :=
    ConcreteCategory.congr_hom ((π K v).map_appLE hU (homOfLE hi).op) s₀
  have hρ : q r=σ r' :=
    (congrArg q he).trans (originalCobleDVRSecondCentre_actual_plane_ratio_read K v U i l hU' W hW hWi)
  exact (congrArg (fun z => σ B₀*z) hρ).trans
    ((map_mul σ B₀ r').symm.trans (congrArg σ
      (originalCobleGammaBinaryAxis_actual_ratio K b i l W hB hWi)))

end EPIPaperISexticProj.E0AlgebraicSpecialization
