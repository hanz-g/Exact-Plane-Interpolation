import EPIPaperISexticOriginalCobleDVRSecondEiCofinalBranchEquations
import EPIPaperICobleWeightedCommonBranchTopCoefficient
import EPIActualRefinementPointResidue
import EPIPaperISexticOriginalCobleDVRSecondActualEiWeightedSymbolOverlap

/-! The top-symbol residue of every actual native coefficient
evaluates at the SAME original field contact as the localized
polynomial branch. The additional denominator of the cofinal
affine chart does not change this morphism into the marked E_i. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open EPI.ActualAffinePolynomialCommonRefinement EPI.ActualAffineRefinementCoefficientNaturality
open EPIPaperI.CobleWBranchSeries EPIPaperI.CobleWeightedPowerSeriesReadback
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev S₂ := OriginalCobleDVRSecondGlobalRees K v
private abbrev P (d t : ℕ) := OriginalCobleActualWPolynomialFrameChart K v d t
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev f (i : Fin 10) := originalCobleActualEiToSecond K v i
private abbrev H := WChartRing K
private abbrev L (D : H K) := Localization.Away D

theorem original_coble_actual_Ei_cofinal_contact_residue
    (i : Fin 10) (d t : ℕ) (P₀ : P K v d t) (T : (S₂ K v).Opens)
    (a : K) (z : Spec (CommRingCat.of K)) (D : H K)
    (r : OriginalCobleActualEiCofinalBranchRefinement K v i d t P₀ T
      (Spec.map (CommRingCat.ofHom (branchPointEval K a)) z) D)
    (p : Spec (CommRingCat.of K) ⟶ E K i)
    (hp : Spec.map (CommRingCat.ofHom (branchPointEval K a)) ≫
      originalCobleActualWPolynomialFullToSecond K v d t P₀ = p ≫ f K v i)
    (hD' : branchPointEval K a r.data.d ≠ 0) :
    ∃ hP : (⊤ : (Spec (CommRingCat.of K)).Opens)≤p⁻¹ᵁ (f K v i ⁻¹ᵁ r.r.chart.A.val),
      ∀ b : Γ(S₂ K v,r.r.chart.A.val),
        branchLocalPointEval K a r.data.d hD'
          (originalCobleActualEiCommonWChartRingMap K r.data.d r.r.chart.A.val r.data.f b) =
        (Scheme.ΓSpecIso (CommRingCat.of K)).hom
          (p.appLE (f K v i ⁻¹ᵁ r.r.chart.A.val) ⊤ hP
            (originalCobleActualEiWeightedResidueRead K v i r.r.chart b)) := by
  let U := r.r.chart.A.val
  let ε := branchLocalPointEval K a r.data.d hD'
  let q := Spec.map (CommRingCat.ofHom ε) ≫ r.data.f
  have hε : ε.comp (algebraMap (H K) (L K r.data.d)) = branchPointEval K a := by
    apply RingHom.ext
    intro p
    exact branchLocalPointEval_polynomial K a r.data.d hD' p
  have hLoc : Spec.map (CommRingCat.ofHom ε)≫localizationArrow r.data.d =
      Spec.map (CommRingCat.ofHom (branchPointEval K a)) := by
    change Spec.map (CommRingCat.ofHom ε)≫Spec.map (CommRingCat.ofHom (algebraMap (H K) (L K r.data.d))) = _
    calc
      _ = Spec.map (CommRingCat.ofHom (algebraMap (H K) (L K r.data.d)) ≫ CommRingCat.ofHom ε) :=
        (Spec.map_comp _ _).symm
      _ = Spec.map (CommRingCat.ofHom (ε.comp (algebraMap (H K) (L K r.data.d)))) :=
        congrArg Spec.map (CommRingCat.ofHom_comp _ _).symm
      _ = _ := congrArg (fun m => Spec.map (CommRingCat.ofHom m)) hε
  have hQ : q≫U.ι=p≫f K v i := by
    calc
      _ = Spec.map (CommRingCat.ofHom ε)≫r.data.f≫U.ι := Category.assoc _ _ _
      _ = Spec.map (CommRingCat.ofHom ε)≫localizationArrow r.data.d≫
          originalCobleActualWPolynomialFullToSecond K v d t P₀ := congrArg (Spec.map (CommRingCat.ofHom ε)≫·) r.data.over
      _ = _ := (Category.assoc _ _ _).symm.trans ((congrArg (·≫originalCobleActualWPolynomialFullToSecond K v d t P₀) hLoc).trans hp)
  have hP : (⊤ : (Spec (CommRingCat.of K)).Opens)≤p⁻¹ᵁ (f K v i ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage,← hQ,Scheme.Hom.comp_preimage,U.ι_preimage_self]
    exact le_rfl
  refine ⟨hP,fun b => ?_⟩
  have hR : originalCobleActualEiWeightedResidueRead K v i r.r.chart b = (f K v i).app U b :=
    r.r.chart.residue_on_coeff b
  exact (actual_refinement_coefficient_at_same_field_point (f K v i) U p r.data.f ε hQ hP b).trans
    (congrArg (fun c => (Scheme.ΓSpecIso (CommRingCat.of K)).hom (p.appLE (f K v i ⁻¹ᵁ U) ⊤ hP c)) hR.symm)
end EPIPaperISexticProj.E0AlgebraicSpecialization
