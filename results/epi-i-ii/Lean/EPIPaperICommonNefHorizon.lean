import EPIPaperICommonNefSeven

/-! The coordinate line X₀ = 0 on the projective plane is the scheme-theoretic closure of its middle chart. -/
namespace EPI.Incidence.Coble.GeometricNef
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame EPI.ActualNormalConnecting
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedIdealLineExact
open TauCeti.AlgebraicGeometry (LineBundleClass InvertibleSheaf)
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_surjective)
open TauCeti.AlgebraicGeometry.Chow
open scoped AlgebraicGeometry
universe u
open EPI.Directional BiranII EPIShared.ActualAtSitesMatrix
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Normal Cusp
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIOneMarkedRees
open ProjectiveMarks BlowCenter CentreCohomology Hartogs BlowBase
open TwoWeights.Lattice
attribute [local instance] Hartogs.over MvPolynomial.gradedAlgebra
variable {K : Type u} [Field K] {v : Ten → K × K} (i : Function.Injective v)

variable {w : Ten → ℝ} {U : Set (Ten → ℝ)}

open Scheme.IdealSheafData TopologicalSpace Order
open EPI.PolynomialJet Bridge
variable {X : Scheme.{u}} {I J : X.IdealSheafData}

open ProjCoordinates (graded lin inclusion space)
open PlaneOverlap (axis)
open Saturation
open MvPolynomial hiding X
open JacobianOpen


abbrev xzero (K : Type u) [Field K] : graded K 2 1 := ⟨MvPolynomial.X 0,lin K 0⟩

abbrev horizon (K : Type u) [Field K] : (ProjectiveMarks.Plane K).IdealSheafData :=
  Hypersurface.ideal ((mem_homogeneousSubmodule 1 (xzero K).val).mp (xzero K).property)

theorem cancel_middle (K : Type u) [Field K] (j : PlaneOverlap.Patch) :
    Cancels (ProjCoordinates.coords K (axis j) (axis .middle))
      (Hypersurface.equation (xzero K).val (axis j)) := by
  change Cancels _ (Hypersurface.equation (MvPolynomial.X 0) _)
  rw [MovingForm.same_coords,MovingForm.same_read,PlaneOverlap.dehom_X]
  cases j with
  | front => exact fun _ _ => one_dvd _
  | middle =>
    change Cancels 1 _
    intro x h
    rwa [one_mul] at h
  | last =>
    change Cancels (MvPolynomial.X 1 : Bin K) (MvPolynomial.X 0)
    exact prime_cancel prime_X (by rw [X_dvd_X];decide)

theorem close_middle (K : Type u) [Field K] :
    close (horizon K) (inclusion K (axis .middle)).opensRange = horizon K := by
  have : IsLocallyNoetherian (space K 2) := plane_noetherian K
  apply Hypersurface.unique
  intro k
  obtain ⟨j,rfl⟩ := RelativeCurve.axis_surjective k
  rw [flat_open,horizon,Hypersurface.restrict,ProjCoordinates.preimage,← open_spec]
  have g := principal_closure (cancel_middle K j) 0
  rw [pow_zero,one_mul] at g
  exact g

end
end EPI.Incidence.Coble.GeometricNef
