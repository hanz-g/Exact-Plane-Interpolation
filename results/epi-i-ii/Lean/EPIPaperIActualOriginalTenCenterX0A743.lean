import EPIPaperIActualOriginalTenCenterX0
import EPI.PointOrder

/-! Identify the real original X₀ center with the affine centre on the same labelled ten
coordinates. The pullback along the already-given projective parameterization is preserved; no
blowup map is constructed. -/
open AlgebraicGeometry
open scoped AlgebraicGeometry

namespace EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.A743

open EPIPaperI.ActualPlaneChartZero
open EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0

noncomputable section
universe u
variable {K : Type u} [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

omit [Field K] in
private theorem eval_coords (a b : K) (i : Fin 2) :
    (if i = 0 then a else b) = EPIOneMarkedRees.markCoordinate (a, b) i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · exact (ite_eq_right (Fin.succ_ne_zero j)).trans rfl

private theorem same_evaluation (a b : K) :
    (pointEval a b).toRingHom =
      MvPolynomial.eval (EPIOneMarkedRees.markCoordinate (a, b)) := by
  have hCoords : (fun i : Fin 2 => if i = 0 then a else b) =
      EPIOneMarkedRees.markCoordinate (a, b) := funext (eval_coords a b)
  apply RingHom.ext
  intro f
  change MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then a else b) f =
    MvPolynomial.eval (EPIOneMarkedRees.markCoordinate (a, b)) f
  exact (congrFun (MvPolynomial.aeval_eq_eval _) f).trans
    (congrArg (fun g : Fin 2 → K => MvPolynomial.eval g f) hCoords)

/-- The exact polynomial evaluation kernel is the affine ideal of the very same ordered pair,
with no independence or distinctness premise. -/
theorem originalPointEval_ker_eq_markedIdeal (a b : K) :
    RingHom.ker (pointEval a b).toRingHom = EPIOneMarkedRees.markedIdeal (a, b) := by
  ext f
  rw [RingHom.mem_ker, same_evaluation]
  exact (EPI.MarkedCenter.vanishes (a, b) f).symm

/-- The actual pullback of the original projective center, on the original X₀ polynomial
parameterization, is the affine centre for the same labelled ten. -/
theorem originalTen_centerIdeal_X₀_eq_A743 (a b : Fin 10 → K)
    (I : (originalPlane K).IdealSheafData)
    (hI : I = ⨅ i, (originalPointX₀ (a i) (b i)).ker) :
    ((I.comap (parameterization K)).ideal ⟨⊤, isAffineOpen_top (affinePlane K)⟩).comap
        (Scheme.ΓSpecIso (CommRingCat.of (Poly₂ K))).inv.hom =
      EPI.MarkedCenter.center (fun i : Fin 10 => (a i, b i)) := by
  refine (originalTen_centerIdeal_X₀ a b I hI).trans ?_
  exact congrArg (fun F : Fin 10 → Ideal (Poly₂ K) => iInf F)
    (funext fun i => originalPointEval_ker_eq_markedIdeal (a i) (b i))

end
end EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.A743
