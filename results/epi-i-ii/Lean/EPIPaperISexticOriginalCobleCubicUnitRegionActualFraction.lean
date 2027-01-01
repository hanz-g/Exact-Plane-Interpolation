import EPIPaperISexticOriginalCobleSexticFrameGeneratesActualTotalIdeal
import EPIPaperISexticOriginalCobleOldGammaTwiceExceptionalPunctureIdeal
import EPICobleCubicSquareRegularFrame

/-! Where the actual cubic is a unit in the original plane frame and
the true Γ+2E_i ideal equals the total F ideal, the literal fraction
gives a regular generator. This is the common local calculation for
the own exceptional fibre and the original puncture (both axes). -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
open EPI.CobleCubicSquareRegularFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev Y := OriginalCobleGluedOldArm K
private abbrev π := originalCobleGluedOldProjection K
private abbrev U (j : Fin 3) := originalCobleCubicSquarePlaneOpen K j
private abbrev total := ((literalSexticOriginalQuotientToPlane K).ker).comap (π K)
private abbrev C (p : planeGrade K 3) (j : Fin 3) (V : (Y K).affineOpens)
    (hV : V.val ≤ (π K) ⁻¹ᵁ U K j) : Γ(Y K,V.val) :=
  (π K).appLE (U K j) V.val hV (originalCoblePlaneHomogeneousChartCoefficient K 3 p j)
private abbrev F (j : Fin 3) (V : (Y K).affineOpens)
    (hV : V.val ≤ (π K) ⁻¹ᵁ U K j) : Γ(Y K,V.val) :=
  (π K).appLE (U K j) V.val hV
    (originalCoblePlaneHomogeneousChartCoefficient K 6 (originalCobleSexticDegreeSixNumerator K) j)

theorem original_coble_cubic_square_fraction_on_actual_unit_region
    (i : Fin 10) (p : planeGrade K 3) (j : Fin 3)
    (V : (Y K).affineOpens) (hV : V.val ≤ (π K) ⁻¹ᵁ U K j)
    (hu : IsUnit (C K p j V hV)) (hF : IsRegular (F K j V hV))
    (hD : (originalCobleOldGammaTwiceExceptionalIdeal K i).ideal V = (total K).ideal V) :
    ∃! w : Γ(Y K,V.val), (C K p j V hV)^2*w = F K j V hV ∧ IsRegular w ∧
      (originalCobleOldGammaTwiceExceptionalIdeal K i).ideal V = Ideal.span (Set.singleton w) := by
  let c := C K p j V hV
  let f := F K j V hV
  let D := originalCobleOldGammaTwiceExceptionalIdeal K i
  obtain ⟨w,hw,hUniq⟩ := cubic_square_unique_residual_generator f c 1 c f
    (one_mul c).symm (by rw [one_pow,one_mul]) isRegular_one hu
  have hf : IsRegular f := hF
  have hProd : IsRegular (c^2*w) := (congrArg (fun x : Γ(Y K,V.val) => IsRegular x) hw.1).mpr hf
  have hwReg : IsRegular w := hProd.of_mul_right
  have hwD : D.ideal V = Ideal.span (Set.singleton w) :=
    hD.trans ((original_coble_actual_old_total_sextic_ideal_generated_by_F_frame K j V hV).trans hw.2.symm)
  refine ⟨w,⟨hw.1,hwReg,hwD⟩,?_⟩
  intro z hz
  exact hUniq z ⟨hz.1,hz.2.2.symm.trans
    (hD.trans (original_coble_actual_old_total_sextic_ideal_generated_by_F_frame K j V hV))⟩

theorem original_coble_cubic_square_fraction_on_actual_old_puncture
    (i : Fin 10) (p : planeGrade K 3) (j : Fin 3)
    (V : (Y K).affineOpens) (hV : V.val ≤ (π K) ⁻¹ᵁ U K j)
    (hP : V.val ≤ (π K) ⁻¹ᵁ originalCobleMarkedPlaneComplement K)
    (hu : IsUnit (C K p j V hV)) (hF : IsRegular (F K j V hV)) :
    ∃! w : Γ(Y K,V.val), (C K p j V hV)^2*w = F K j V hV ∧ IsRegular w ∧
      (originalCobleOldGammaTwiceExceptionalIdeal K i).ideal V = Ideal.span (Set.singleton w) :=
  original_coble_cubic_square_fraction_on_actual_unit_region K i p j V hV hu hF
    (original_coble_old_Gamma_twice_exceptional_and_total_eq_on_actual_puncture K i V hP)

end EPIPaperISexticProj.E0AlgebraicSpecialization
