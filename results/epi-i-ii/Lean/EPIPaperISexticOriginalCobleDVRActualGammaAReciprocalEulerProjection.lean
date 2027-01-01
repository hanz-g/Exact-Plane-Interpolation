import EPIPaperISexticOriginalCobleDVRActualGammaAFiniteEulerProjection
import EPIPaperISexticOriginalCobleDVRActualGammaAReciprocalEulerOrderedData
import EPIPaperISexticOriginalCobleDVRActualGammaAReciprocalCoordinate
import EPIPaperISexticOriginalCobleDVRSecondWAxisEulerProjection

/-! The reciprocal Euler map on the whole same original Γ_A pullback.
Its own ordered native pair retains the finite τ index; its coefficient
is the square of the literal reciprocal coordinate read in the very
same Γ quotient. The base e and the actual pullback are those of Q. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev a := originalCobleGammaConormalAChart K
private abbrev q := originalCobleDVRSecondGlobalWToGamma K (v K)
private abbrev j (A : D K) := originalCobleDVRSecondCenterAffineChart K (v K) (U K A)
private abbrev R (A : D K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev P (A : D K) (Q : R K A) := OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K A Q

abbrev originalCobleDVRActualGammaAReciprocalEulerDelta (A : D K) :=
  (originalCobleDVRActualGammaAReciprocalCoordinate K A)^2

def originalCobleDVRActualGammaAReciprocalEulerProjection
    (A : D K) (Q : R K A) (P₀ : P K A Q) : pullback (a K) (q K) ⟶ Proj (grade K) :=
  (originalCobleDVRActualGammaAFiniteEulerPullbackIso K A Q).hom≫
    originalCobleDVRSecondW_axisEulerProjection K (v K) (U K A) Q.t P₀.s P₀.R
      1 0 (originalCobleDVRActualGammaAReciprocalEulerDelta K A) true

theorem originalCobleDVRActualGammaAReciprocalEulerProjection_cartesian
    (A : D K) (Q : R K A) (P₀ : P K A Q) :
    IsPullback (originalCobleDVRActualGammaAReciprocalEulerProjection K A Q P₀)
      (pullback.fst (a K) (q K))
      (standardBinaryProjection K) (a K≫originalCobleDVRSecondEulerGammaToK K (v K)) := by
  let EΓ := originalCobleDVRActualGammaAFiniteEulerPullbackIso K A Q
  let hPB := originalCobleDVRActualGammaAFiniteEuler_base_change K A Q
  let δ := originalCobleDVRActualGammaAReciprocalEulerDelta K A
  let z := originalCobleDVRSecondW_axisEulerProjection K (v K) (U K A) Q.t P₀.s P₀.R 1 0 δ true
  have hz := originalCobleDVRSecondW_axisEulerProjection_cartesian K (v K) (U K A) Q.t P₀.s P₀.R 1 0 δ true
  have h : IsPullback (EΓ.hom≫z) (pullback.fst (a K) (q K)) (standardBinaryProjection K)
      (Q.e.hom≫originalCobleDVRSecondCentreActualToK K (v K) (U K A)) :=
    hz.of_iso' EΓ (Iso.refl _) Q.e (Iso.refl _)
      (Category.comp_id _).symm hPB.isoPullback_hom_fst
      (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id])
      (by simp only [Iso.refl_hom, Category.comp_id])
  exact (congrArg (fun b => IsPullback (EΓ.hom≫z) (pullback.fst (a K) (q K))
    (standardBinaryProjection K) b) (originalCobleDVRActualGammaAFiniteEuler_base_toK K A Q)).mp h

end EPIPaperISexticProj.E0AlgebraicSpecialization
