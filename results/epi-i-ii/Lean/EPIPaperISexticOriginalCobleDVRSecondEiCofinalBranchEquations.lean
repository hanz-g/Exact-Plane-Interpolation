import EPIPaperISexticOriginalCobleDVRSecondEiCofinalBranchRefinement
import EPIPaperISexticOriginalCobleDVRSecondEiBranchUnitsOnCommonChart

/-! Carry the exact original ambient g-chart radius/slope equations
through the actual localized cofinal refinement to the same chosen
weighted total-family chart. The new denominator remains nonzero
at the same field contact. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory TopologicalSpace Scheme.IdealSheafData
open EPI.ActualAffineRefinementCoefficientNaturality
open EPI.ActualAffinePolynomialCommonRefinement EPIPaperI.CobleWBranchSeries
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev S₂ := OriginalCobleDVRSecondGlobalRees K v
private abbrev P (d t : ℕ) := OriginalCobleActualWPolynomialFrameChart K v d t
private abbrev H := WChartRing K
private abbrev L (D : H K) := Localization.Away D
private abbrev J := originalCobleDVRSecondPulledFirstExceptionalIdeal K v
private abbrev V := originalCobleDVRSecondActualOldAmbientIdeal K v

omit [CharZero K] [IsAlgClosed K] in
theorem original_coble_branch_field_point_mem_basicOpen_iff
    (a : K) (z : Spec (CommRingCat.of K)) (D : H K) :
    Spec.map (CommRingCat.ofHom (branchPointEval K a)) z ∈ PrimeSpectrum.basicOpen D ↔
      branchPointEval K a D ≠ 0 := by
  change branchPointEval K a D ∉ z.asIdeal ↔ branchPointEval K a D ≠ 0
  let _ : z.asIdeal.IsPrime := z.isPrime
  rw [Ideal.eq_bot_of_prime z.asIdeal,Ideal.mem_bot]

theorem original_coble_actual_cofinal_branch_equations_from_ambient
    (i : Fin 10) (d t : ℕ) (P₀ : P K v d t) (T : (S₂ K v).affineOpens)
    (a : K) (z : Spec (CommRingCat.of K)) (D : H K)
    (r : OriginalCobleActualEiCofinalBranchRefinement K v i d t P₀ T.val
      (Spec.map (CommRingCat.ofHom (branchPointEval K a)) z) D)
    (gOld : Spec (CommRingCat.of (L K D)) ⟶ T.val.toScheme)
    (hgOld : gOld ≫ T.val.ι = localizationArrow D ≫ originalCobleActualWPolynomialFullToSecond K v d t P₀)
    (u₀ v₀ : Γ(S₂ K v,T.val))
    (hJ : (J K v).ideal T = Ideal.span {u₀})
    (hV : (V K v).ideal T = Ideal.span {v₀})
    (rad slope : (L K D)ˣ)
    (hR : originalCobleActualEiCommonWChartRingMap K D T.val gOld u₀ =
      algebraMap (H K) (L K D) (Y K-Polynomial.C (Polynomial.C a))*↑rad)
    (hS : originalCobleActualEiCommonWChartRingMap K D T.val gOld v₀ =
      algebraMap (H K) (L K D) (Z K-(Y K)^2)*↑slope) :
    branchPointEval K a r.data.d ≠ 0 ∧
      ∃ β δ : (L K r.data.d)ˣ,
        originalCobleActualEiCommonWChartRingMap K r.data.d r.r.chart.A.val r.data.f r.r.chart.radius =
          algebraMap (H K) (L K r.data.d) (Y K-Polynomial.C (Polynomial.C a))*↑β ∧
        originalCobleActualEiCommonWChartRingMap K r.data.d r.r.chart.A.val r.data.f r.r.chart.oldEquation =
          algebraMap (H K) (L K r.data.d) (Z K-(Y K)^2)*↑δ := by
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
  have hR' : originalCobleActualEiCommonWChartRingMap K D' T.val gNew u₀ =
      algebraMap (H K) (L K D') (Y K-Polynomial.C (Polynomial.C a))*↑rad' := by
    rw [hF,hR,map_mul,hAlg]
    rfl
  have hS' : originalCobleActualEiCommonWChartRingMap K D' T.val gNew v₀ =
      algebraMap (H K) (L K D') (Z K-(Y K)^2)*↑slope' := by
    rw [hF,hS,map_mul,hAlg]
    rfl
  refine ⟨(original_coble_branch_field_point_mem_basicOpen_iff K a z D').mp r.data.contains,?_⟩
  exact original_coble_actual_Ei_branch_units_on_common_chart K v i r.r.chart T r.leT a D' g
    u₀ v₀ hJ hV rad' slope' hR' hS'

end EPIPaperISexticProj.E0AlgebraicSpecialization
