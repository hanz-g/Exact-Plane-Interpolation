import EPIPaperIScalarSpeeds

/-! The triangular cost cancels in the difference. In particular the upper error is exactly the original loss complement. -/
namespace EPI.Incidence.Coble.TwoWeights.Branch
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Marked hiding X
open Copies (SpecOf)
open ProjectiveMarks BlowCenter IntegralFiber SmoothingWithArcs
open Scheme.IdealSheafData
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix Bridge Hartogs
open EPI.PolynomialJet EPI.Incidence.Coble.Normal Transverse Cusp
open EPI.ActualNormalConnecting
attribute [local instance] Hartogs.over overClosed
attribute [local instance 2100] Field.toCommRing
universe u
variable {K S : Type u} [Field K] [Field S] [Algebra K S]
variable {v : Ten → K × K} {f s : Bin K} {P : Fin 2 → K} {A B D : Div}
variable {ρ : Coord s →ₐ[K] PowerSeries S}

open EPI.Mixed EPI.Elliptic

open BinaryFrame
attribute [local instance] BinaryFrame.row_coherent
variable {C : Realized K (strict v fast)} {G : Realized K (strict v slow)}
   (i : Function.Injective v) (t : AtTrace (K:=K) (traceIdeal G C.ideal) K)
   (R : G.rows) (D : Div)

variable {i t R D} {a x : ℤ} {n : ℕ} {w : ℝ}
open EPI.Elliptic.Scalar


theorem scalar_extra (q : Tests a x n w) :
    amount (n+1) (lengths (n+1) (weights (n+1) (higher a x n w))) -
      amount (n+1) (lengths (n+1) (slowWeights a (n+1) w)) =
      (n+1:ℤ)-a-x-EPI.Elliptic.loss a x (n+1) w := by
  have j := rows_large (o:=0) (n:=n+1) q.nonneg (by simpa using q.gap)
  rw [slow_weights_top,cost (fun i e => (q.squares.large.positive i e).le),
    cost (fun i e => le_trans (show (0:ℤ) ≤ 2 by decide) (j i e)),add_sub_add_left_eq_sub]
  exact q.squares.extra

end
end EPI.Incidence.Coble.TwoWeights.Branch
