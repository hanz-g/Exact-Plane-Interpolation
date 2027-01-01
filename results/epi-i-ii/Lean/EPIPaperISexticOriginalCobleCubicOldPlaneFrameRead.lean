import EPIPaperISexticOriginalCobleCubicThroughOtherNine
import EPIPaperISexticOriginalCobleOldPlaneCenterBridge

/-! The cubic numerator (p/Y₀³) in the actual original plane frame,
and its read at the originally paired nodes, are precisely the
polynomial used in the old blow-up coefficient ring. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj HomogeneousLocalization
open EPIPaperI.ActualPlaneChartZero (Poly₂ dehomogenize)
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark (pointEval)
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

abbrev originalCobleCubicPlaneNumerator (p : planeGrade K 3) : Tgt0 K :=
  Away.mk (planeGrade K) (planeY_grade K 0) 3 p.val
    (by simpa only [Nat.nsmul_eq_mul,mul_one] using p.property)

abbrev originalCobleCubicOnOldAffinePlane (p : planeGrade K 3) : Poly₂ K :=
  dehomogenize K (originalCobleCubicPlaneNumerator K p)

omit [CharZero K] [IsAlgClosed K] in
theorem originalCobleCubicNativeChartPullback (p : planeGrade K 3) :
    chartPullback K (originalCobleCubicPlaneNumerator K p) = chartPolynomial K p.val := by
  have h₀ : chartPolynomial K (planeY K 0) = 1 := by
    rw [chartPolynomial_Y]
    rfl
  have hu : (targetDenom K).unit = 1 := Units.ext ((targetDenom K).unit_spec.trans h₀)
  change Away.lift (planeGrade K) (chartPolynomial K) (targetDenom K)
    (originalCobleCubicPlaneNumerator K p) = _
  unfold originalCobleCubicPlaneNumerator
  rw [Away.lift_mk,hu,one_pow,inv_one]
  change chartPolynomial K p.val * 1 = _
  exact mul_one _

theorem originalCobleCubicOldPlaneEvaluationAtSameMark (p : planeGrade K 3) (i : ActualE0PairIndex) :
    (pointEval (originalCobleMarkedPlaneCoordinate K i 0)
      (originalCobleMarkedPlaneCoordinate K i 1))
        (originalCobleCubicOnOldAffinePlane K p) = originalCobleCubicAtNode K i p.val := by
  let a := EPI.Roster.embed K (EPI.Roster.model.left i)
  let ha : IsUnit a := EPI.Roster.model.left_unit (EPI.Roster.embed K) (EPI.Roster.embed_injective K) i
  let ε := actualAChartPointAt K a ha
  let g := originalCobleCubicPlaneNumerator K p
  have he : originalCobleMarkedPlaneChartRead K i g = ε (chartPullback K g) :=
    congrArg ε (RingHom.congr_fun (literalY0AffineImageToNamedChart_factor K) g)
  have hε : ε.toRingHom.comp (algebraMap K (SrcA K)) = RingHom.id K :=
    RingHom.ext ε.commutes
  have hRead : ε (chartPolynomial K p.val) = originalCobleCubicAtNode K i p.val := by
    change ε.toRingHom (MvPolynomial.eval₂Hom (algebraMap K (SrcA K)) (chartCoordinates K) p.val) = _
    exact (MvPolynomial.map_eval₂Hom (algebraMap K (SrcA K)) (chartCoordinates K) ε.toRingHom p.val).trans
      ((congrArg (fun f : K →+* K => MvPolynomial.eval₂Hom f
        (fun j => ε.toRingHom (chartCoordinates K j)) p.val) hε).trans (by rfl))
  have hMark := RingHom.congr_fun (originalCobleMarkedPlaneChartRead_over_old_chart K i) g
  exact hMark.symm.trans (he.trans
    ((congrArg ε (originalCobleCubicNativeChartPullback K p)).trans hRead))

end EPIPaperISexticProj.E0AlgebraicSpecialization
