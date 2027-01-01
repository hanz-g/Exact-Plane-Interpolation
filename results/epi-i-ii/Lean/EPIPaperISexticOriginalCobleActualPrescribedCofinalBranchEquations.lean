import EPIPaperISexticOriginalCobleDVRSecondEiCofinalBranchEquations
import EPIPaperICobleWeightedCommonBranchTopCoefficient

/-! On a cofinal chart whose weighted generators are the literal
restrictions of the two actual prescribed physical generators,
the localized branch factors are the same factors transported by
the original localization map. Their evaluations at the same
marked point do not acquire an arbitrary scalar. -/
noncomputable section
namespace EPIPaperI.CobleWeightedPowerSeriesReadback
open EPIPaperI.CobleWBranchSeries
open scoped Polynomial
set_option autoImplicit false
universe u
variable (K : Type u) [Field K]
private abbrev L (D : WChartRing K) := Localization.Away D

theorem branch_local_point_eval_comp_same_polynomial
    (a : K) (D D' : WChartRing K) (hD : branchPointEval K a D ≠ 0)
    (hD' : branchPointEval K a D' ≠ 0) (ρ : L K D →+* L K D')
    (hρ : ρ.comp (algebraMap (WChartRing K) (L K D)) = algebraMap (WChartRing K) (L K D')) :
    (branchLocalPointEval K a D' hD').comp ρ = branchLocalPointEval K a D hD := by
  apply IsLocalization.ringHom_ext (Submonoid.powers D)
  apply RingHom.ext
  intro p
  change branchLocalPointEval K a D' hD' (ρ (algebraMap (WChartRing K) (L K D) p)) =
    branchLocalPointEval K a D hD (algebraMap (WChartRing K) (L K D) p)
  have hp : ρ (algebraMap (WChartRing K) (L K D) p) =
      algebraMap (WChartRing K) (L K D') p := RingHom.congr_fun hρ p
  exact (congrArg (branchLocalPointEval K a D' hD') hp).trans
    ((branchLocalPointEval_polynomial K a D' hD' p).trans
      (branchLocalPointEval_polynomial K a D hD p).symm)

end EPIPaperI.CobleWeightedPowerSeriesReadback

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.IdealSheafData
open EPI.ActualAffineRefinementCoefficientNaturality EPI.ActualAffinePolynomialCommonRefinement
open EPIPaperI.CobleWBranchSeries EPIPaperI.CobleWeightedPowerSeriesReadback
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev S₂ := OriginalCobleDVRSecondGlobalRees K v
private abbrev P (d t : ℕ) := OriginalCobleActualWPolynomialFrameChart K v d t
private abbrev H := WChartRing K
private abbrev L (D : H K) := Localization.Away D

theorem original_coble_actual_prescribed_cofinal_branch_equations
    (i : Fin 10) (d t : ℕ) (P₀ : P K v d t) (T : (S₂ K v).affineOpens)
    (a : K) (z : Spec (CommRingCat.of K)) (D : H K)
    (r : OriginalCobleActualEiCofinalBranchRefinement K v i d t P₀ T.val
      (Spec.map (CommRingCat.ofHom (branchPointEval K a)) z) D)
    (gOld : Spec (CommRingCat.of (L K D)) ⟶ T.val.toScheme)
    (hgOld : gOld ≫ T.val.ι = localizationArrow D ≫ originalCobleActualWPolynomialFullToSecond K v d t P₀)
    (u₀ v₀ : Γ(S₂ K v,T.val))
    (hu : r.r.chart.radius = (S₂ K v).presheaf.map (homOfLE r.leT).op u₀)
    (hv : r.r.chart.oldEquation = (S₂ K v).presheaf.map (homOfLE r.leT).op v₀)
    (rad slope : (L K D)ˣ) (hD : branchPointEval K a D ≠ 0)
    (hR : originalCobleActualEiCommonWChartRingMap K D T.val gOld u₀ =
      algebraMap (H K) (L K D) (Y K-Polynomial.C (Polynomial.C a))*↑rad)
    (hS : originalCobleActualEiCommonWChartRingMap K D T.val gOld v₀ =
      algebraMap (H K) (L K D) (Z K-(Y K)^2)*↑slope) :
    ∃ hD' : branchPointEval K a r.data.d ≠ 0,
      let rad' := Units.map r.data.ρ.toMonoidHom rad
      let slope' := Units.map r.data.ρ.toMonoidHom slope
      originalCobleActualEiCommonWChartRingMap K r.data.d r.r.chart.A.val r.data.f r.r.chart.radius =
          algebraMap (H K) (L K r.data.d) (Y K-Polynomial.C (Polynomial.C a))*↑rad' ∧
      originalCobleActualEiCommonWChartRingMap K r.data.d r.r.chart.A.val r.data.f r.r.chart.oldEquation =
          algebraMap (H K) (L K r.data.d) (Z K-(Y K)^2)*↑slope' ∧
      branchLocalPointEval K a r.data.d hD' (↑rad' : L K r.data.d) = branchLocalPointEval K a D hD ↑rad ∧
      branchLocalPointEval K a r.data.d hD' (↑slope' : L K r.data.d) = branchLocalPointEval K a D hD ↑slope := by
  let D' := r.data.d
  let ρ := r.data.ρ
  let g := r.data.f
  let gNew := g ≫ (S₂ K v).homOfLE r.leT
  have hG : gNew = Spec.map (CommRingCat.ofHom ρ) ≫ gOld :=
    original_coble_actual_Ei_cofinal_branch_over_same_ambient K v i d t P₀ T.val _ D r gOld hgOld
  have hF (x : Γ(S₂ K v,T.val)) :
      originalCobleActualEiCommonWChartRingMap K D' T.val gNew x =
        ρ (originalCobleActualEiCommonWChartRingMap K D T.val gOld x) := by
    rw [hG]
    exact actual_refinement_coefficient_precompose_Spec_map T.val gOld ρ x
  have hAlg (x : H K) : ρ (algebraMap (H K) (L K D) x) = algebraMap (H K) (L K D') x :=
    RingHom.congr_fun r.data.scalar x
  let rad' := Units.map ρ.toMonoidHom rad
  let slope' := Units.map ρ.toMonoidHom slope
  have hD' : branchPointEval K a D' ≠ 0 :=
    (original_coble_branch_field_point_mem_basicOpen_iff K a z D').mp r.data.contains
  have he := branch_local_point_eval_comp_same_polynomial K a D D' hD hD' ρ r.data.scalar
  refine ⟨hD',?_,?_,?_,?_⟩
  · let Rmap := originalCobleActualEiCommonWChartRingMap K D' r.r.chart.A.val g
    have hN : Rmap ((S₂ K v).presheaf.map (homOfLE r.leT).op u₀) =
        originalCobleActualEiCommonWChartRingMap K D' T.val gNew u₀ :=
      (actual_refinement_coefficient_nested_open r.leT g u₀).symm
    exact (congrArg Rmap hu).trans (hN.trans ((hF u₀).trans
      ((congrArg ρ hR).trans ((map_mul ρ _ _).trans
        (congrArg (fun x => x * ρ (↑rad : L K D)) (hAlg _))))))
  · let Rmap := originalCobleActualEiCommonWChartRingMap K D' r.r.chart.A.val g
    have hN : Rmap ((S₂ K v).presheaf.map (homOfLE r.leT).op v₀) =
        originalCobleActualEiCommonWChartRingMap K D' T.val gNew v₀ :=
      (actual_refinement_coefficient_nested_open r.leT g v₀).symm
    exact (congrArg Rmap hv).trans (hN.trans ((hF v₀).trans
      ((congrArg ρ hS).trans ((map_mul ρ _ _).trans
        (congrArg (fun x => x * ρ (↑slope : L K D)) (hAlg _))))))
  · exact RingHom.congr_fun he (↑rad : L K D)
  · exact RingHom.congr_fun he (↑slope : L K D)

end EPIPaperISexticProj.E0AlgebraicSpecialization
