import EPIEllipticScalarCounts
import EPIPaperICommonGermOrderedWeights

/-! In quotient order the real-speed flag is precisely the reversal of the manuscript rows. No rational approximation is needed. -/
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


theorem slow_weights_as_rows (a : ℤ) (n o : ℕ) (w : ℝ) (i : ℕ) (p : i ≤ n) :
    slowWeights a (n+o) w i = weights n (EPI.Elliptic.rows a w o) i := by
  rw [slowWeights,min_eq_left (show i ≤ n+o by omega),quotientLength,weights,
    EPI.Elliptic.rows,Nat.cast_add,Nat.cast_sub p,
    show w*(↑n+↑o-(i:ℝ)) = ((o:ℝ)+(↑n-↑i))*w by ring]

theorem scalar_small (q : Tests a x n w) :
    ∀ i ≤ n, weights n (EPI.Elliptic.lower a x n w) i ≤ slowWeights a (n+1) w i := by
  intro i v
  rw [slow_weights_as_rows a n 1 w i v]
  exact Int.toNat_le_toNat (q.squares.drop _ (Nat.sub_le _ _))

theorem scalar_large (q : Tests a x n w) :
    ∀ i ≤ n+1, slowWeights a (n+1) w i ≤ weights (n+1) (higher a x n w) i := by
  intro i v
  rw [slow_weights_as_rows a (n+1) 0 w i v]
  exact Int.toNat_le_toNat (q.squares.add _ (Nat.sub_le _ _))

theorem slow_weights_top (a : ℤ) (n : ℕ) (w : ℝ) :
    slowWeights a n w = weights n (EPI.Elliptic.rows a w 0) := by
  funext i
  have e := slow_weights_as_rows a n 0 w (min i n) (min_le_right _ _)
  simpa only [Nat.add_zero,slowWeights,weights,min_assoc,min_self,
    show n - min i n = n - i by omega] using e

end
end EPI.Incidence.Coble.TwoWeights.Branch
