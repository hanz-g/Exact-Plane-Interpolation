import EPIPlaneIndependentTargets

/-! Prescribe arbitrary formal values on both transverse equations, fixing the point of intersection. -/
namespace EPI.Incidence.Coble.SmoothingWithArcs
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
universe u
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Normal EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Bridge
open EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.FastCurve EPI.Incidence.Coble.BlowBase
open EPI.Incidence.Coble.SmoothFiber EPI.Incidence.Coble.NormalBase
open EPI.Incidence.Coble.ParameterOpen EPI.Incidence.Coble.CommonOpen
open EPI.Incidence.Image EPIOneMarkedRees
open EPI.Incidence.Coble.Crossing EPI.Incidence.Coble.CenterMeet
open EPI.Incidence.Coble.CurveField EPI.Incidence.Coble.MarkedSlice
open EPI.Incidence.Coble.IntegralSpecialization EPI.Incidence.Coble.Cusp
open EPIShared.ActualAtSitesMatrix BiranII Module
attribute [local instance 2100] Field.toCommRing
variable {K : Type u} [Field K]

open TwoWeights ShortContact

open CentralJets EPI.Directional

open EPI.ActualNormalConnecting Transverse

open AlgebraicGeometry.Scheme.Modules
open EPI.PolynomialJet
open BiranII.NativeStandardProjectivePlaneIntegral

open TangentBase (ConormalPair conormal_pair)

open Germ
open EPI.Mixed Filter Topology


open EPI.Elliptic
open scoped TensorProduct
variable {v : Ten → K × K} {f s : Bin K}
variable {Y : Actual v slow s} {D : Div} {P : Powers} {z : ℚ}

open EPIPaperI.ActualInitialWeightIdeals PowerSeries
variable {n o i j : ℕ} {S : Type u} [Field S]

variable [Algebra K S]

open EPI.Incidence.Coble.MarkedMeet
variable {u : Fin 2 → K}

theorem local_eval (w : Fin 2 → PowerSeries K) (x : PowerSeries K) (s : Bin K) :
    MvPolynomial.eval w (localEquation s x) = 0 ↔ MvPolynomial.aeval w s = x := by
  rw [localEquation,map_sub,sub_eq_zero,MvPolynomial.eval_map,MvPolynomial.eval_C,
    MvPolynomial.aeval_def]
  rfl

theorem prescribe_cross (e : MvPolynomial.eval u f = 0) (d : MvPolynomial.eval u s = 0)
    (a : ¬ FastSmooth.Tangent u f s) {x y : PowerSeries K}
    (i : PowerSeries.constantCoeff x = 0) (j : PowerSeries.constantCoeff y = 0) :
    ∃ w : Fin 2 → PowerSeries K, PowerSeries.constantCoeff ∘ w = u ∧
      MvPolynomial.aeval w f = x ∧ MvPolynomial.aeval w s = y := by
  let F := ![localEquation f x,localEquation s y]
  have k : OntoRows F u := by
    intro z
    obtain ⟨t,p,q⟩ := arbitrary_targets a (z 0) (z 1)
    refine ⟨t,?_⟩
    funext l
    fin_cases l
    · change Image.diff u (MvPolynomial.map PowerSeries.constantCoeff (localEquation f x)) t = z 0
      rwa [local_reduce i]
    change Image.diff u (MvPolynomial.map PowerSeries.constantCoeff (localEquation s y)) t = z 1
    rwa [local_reduce j]
  have h : ∀ l, MvPolynomial.eval u (MvPolynomial.map PowerSeries.constantCoeff (F l)) = 0 := by
    intro l
    fin_cases l
    · exact (congrArg (MvPolynomial.eval u) (local_reduce i f)).trans e
    exact (congrArg (MvPolynomial.eval u) (local_reduce j s)).trans d
  obtain ⟨w,p,q⟩ := MarkedMeet.solve_rows k h
  exact ⟨w,p,(local_eval w x f).mp (q 0),(local_eval w y s).mp (q 1)⟩

end
end EPI.Incidence.Coble.SmoothingWithArcs
