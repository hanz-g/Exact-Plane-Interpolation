import EPIPaperICommonTraceChart
import EPIPaperICommonGermTopInjection
import EPIPaperICommonGermTwoSheets

/-! The exact number of allowed conditions in quotient order, with no loss to natural-number truncation. -/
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

variable {i t R D} (b : FrameAt i t R D)
variable {n o : ℕ} {L : Powers} {z : ℚ}
open Disk
open scoped LaurentSeries
variable {k : Type u} [Field k] [CharZero k] [Algebra (LaurentSeries k) S]
    {τ : Torus k D} {l : ℕ → ℤ}
variable {a : ℤ} {c : ℕ} {m w : ℝ}
open Module

variable {τ₀ τ₁ : Torus k D} {d e r : ℕ}

open Finset
theorem slow_cost (y : RangeData D m a c w) :
    (↑(∑ j : Fin (c+1), slowWeights a c w j) : ℤ) = amount c (EPI.Elliptic.rows a w 0) := by
  have t := rows_large (n:=c) (o:=0) (a:=a) y.pos.le (by
    simp only [Nat.cast_zero,zero_add]
    linarith [y.gap])
  rw [amount,Nat.cast_sum,Fin.sum_univ_eq_sum_range
    (fun j => (slowWeights a c w j : ℤ)),← sum_range_reflect (fun j => (slowWeights a c w j : ℤ))]
  refine sum_congr rfl fun j f => ?_
  have k := Nat.le_of_lt_succ (mem_range.mp f)
  have q := t j k
  rw [slowWeights,Nat.add_sub_cancel,min_eq_left (Nat.sub_le _ _),
    ← from_quotient a c c 0 w rfl j k,Int.toNat_of_nonneg (by omega)]

theorem total_slow_cost (y : RangeData D m a (n+1) w) :
    (n+2:ℤ)*(n+1-2*(EPI.Mixed.numbers D).x) -
      2 * (↑(∑ j : Fin (n+1+1), slowWeights a (n+1) w j) : ℤ) =
    2*((n+1:ℤ)-a-(EPI.Mixed.numbers D).x-EPI.Elliptic.loss a (EPI.Mixed.numbers D).x (n+1) w) := by
  rw [slow_cost y]
  exact (signs a _ n w).2

end
end EPI.Incidence.Coble.TwoWeights.Branch
