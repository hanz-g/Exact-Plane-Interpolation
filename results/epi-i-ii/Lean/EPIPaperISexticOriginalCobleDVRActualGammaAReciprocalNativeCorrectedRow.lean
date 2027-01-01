import EPIPaperISexticOriginalCobleDVRActualGammaAReciprocalEulerOrderedData
import EPIPaperISexticOriginalCobleDVRActualGammaAReciprocalCoordinate
import EPIPaperISexticOriginalCobleDVRActualGammaACoefficientNontrivial
import EPIPaperICobleSecondNativeEulerShearedRowRatios

/-! The actual corrected reciprocal row x̃²g∞−τ is nonzero in the
same original Γ_A native centre: on its true second chart the old
τ/g∞ is the polynomial X, not a coefficient. The lift of the literal
reciprocal coordinate is chosen in the same actual first-affine ring. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev Y := originalCobleDVRFirstGlued K (v K)
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev I (A : D K) := (originalCobleDVRSecondCenter K (v K)).ideal (U K A)
private abbrev R (A : D K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev P (A : D K) (Q : R K A) := OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K A Q
private abbrev q (A : D K) := Ideal.Quotient.mk (I K A)

def originalCobleDVRActualGammaAReciprocalCoordinateLift (A : D K) :
    Γ(Y K,(U K A).val) :=
  Classical.choose (Ideal.Quotient.mk_surjective (originalCobleDVRActualGammaAReciprocalCoordinate K A))

theorem originalCobleDVRActualGammaA_reciprocal_lift_eq (A : D K) :
    q K A (originalCobleDVRActualGammaAReciprocalCoordinateLift K A) =
      originalCobleDVRActualGammaAReciprocalCoordinate K A :=
  Classical.choose_spec (Ideal.Quotient.mk_surjective (originalCobleDVRActualGammaAReciprocalCoordinate K A))

theorem original_Coble_DVR_GammaA_reciprocal_native_row_nonzero
    (A : D K) (Q : R K A) (P₀ : P K A Q) (δ : Γ(Y K,(U K A).val)) :
    δ*P₀.s.val-Q.t.val ≠ 0 := by
  let _ : Nontrivial (OriginalCobleDVRSecondCentreAffineRing K (v K) (U K A)) :=
    original_Coble_DVR_actual_GammaA_centre_coefficient_nontrivial K A
  intro he
  have hI : Q.t.val-(0*Q.t.val+δ*P₀.s.val) ∈ (I K A)^2 := by
    rw [zero_mul,zero_add,(sub_eq_zero.mp he),sub_self]
    exact ((I K A)^2).zero_mem
  have hr := nativeExceptional_ratio_changes_by_conormal_affine_transition
    (I K A) P₀.s Q.t Q.t 0 δ hI
  simp only [map_zero,zero_mul,zero_add] at hr
  have hX : (Polynomial.X : (OriginalCobleDVRSecondCentreAffineRing K (v K) (U K A))[X]) =
      Polynomial.C (q K A δ) :=
    P₀.R.e₁X.symm.trans ((congrArg P₀.R.e₁ hr).trans (P₀.R.e₁C (q K A δ)))
  have h := congrArg (fun p : (OriginalCobleDVRSecondCentreAffineRing K (v K) (U K A))[X] =>
    p.coeff 1) hX
  have h' : (1 : OriginalCobleDVRSecondCentreAffineRing K (v K) (U K A)) = 0 := by
    simpa only [Polynomial.coeff_X_one, Polynomial.coeff_C, Nat.one_ne_zero, ite_false] using h
  exact one_ne_zero h'

def originalCobleDVRActualGammaAReciprocalCorrectedNativeRow
    (A : D K) (Q : R K A) (P₀ : P K A Q) : actualReesIndex (I K A) :=
  reciprocalEulerNativeRow (I K A) P₀.s Q.t
    ((originalCobleDVRActualGammaAReciprocalCoordinateLift K A)^2)
    (original_Coble_DVR_GammaA_reciprocal_native_row_nonzero K A Q P₀ _)

end EPIPaperISexticProj.E0AlgebraicSpecialization
