import EPIPlaneSeriesPieces
import EPIPlaneTaylorLength

/-! A sharp Bézout bound at a single smooth branch, including arbitrary scalar combinations after base change. -/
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

open LinearMap
open MvPolynomial (totalDegree_mul totalDegree_mul_of_isDomain restrictTotalDegree mem_restrictTotalDegree)
open scoped TensorProduct
variable {d m r : ℕ}

variable {ρ : Coord s →ₐ[K] PowerSeries S}

theorem branch_bezout (h : s ≠ 0) (i : Function.Injective (ρ.toLinearMap.liftBaseChange S))
    (a : SimpleZero (ρ (res s f))) {g : PowerSeries S}
    (w : g ∈ seriesPiece ρ d) (b : g ≠ 0) (v : PowerSeries.X ^ r ∣ g) :
    r ≤ s.totalDegree*d := by
  let m := r*f.totalDegree
  have t (j : ℕ) (k : j < r) :
      ρ (res s f)^j ∈ seriesPiece ρ (s.totalDegree+m+d) := by
    rw [series_span]
    have z : j*f.totalDegree ≤ m := Nat.mul_le_mul_right _ k.le
    refine Submodule.subset_span ⟨f^j,(MvPolynomial.totalDegree_pow f j).trans (by omega),?_⟩
    rw [map_pow,map_pow]
  have p := vanishing_budget (seriesPiece ρ (s.totalDegree+m)) _ a
    (u:=1) (by rw [map_one]; exact one_ne_zero)
    (fun j k => by rw [one_mul]; exact t j k) b
    (fun _ u => by rw [mul_comm]; exact series_mul u w) v
  rw [series_rank i,series_rank i,piece_growth h] at p
  omega

theorem branch_separation (h : s ≠ 0) (i : Function.Injective (ρ.toLinearMap.liftBaseChange S))
    (a : SimpleZero (ρ (res s f))) {g : PowerSeries S}
    (w : g ∈ seriesPiece ρ d) (v : ∀ j ≤ s.totalDegree*d, PowerSeries.coeff j g = 0) :
    g = 0 := by
  by_contra b
  exact (Nat.not_succ_le_self _) (branch_bezout h i a w b
    (PowerSeries.X_pow_dvd_iff.mpr fun j t => v j (Nat.le_of_lt_succ t)))

end
end EPI.Incidence.Coble.SmoothingWithArcs
