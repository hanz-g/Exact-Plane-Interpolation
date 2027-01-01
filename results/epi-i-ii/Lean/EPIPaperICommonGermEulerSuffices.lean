import EPIPaperICommonGermFullPower

/-! The lower bound for the filtered power follows already from the Euler lower bound for the ordinary power. -/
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
open MonoidalCategory AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision

def eulerBound (i : Function.Injective v) (R : G.rows) (D : Div) (n : ℕ) : Prop :=
  (n+1:ℤ)*(n-2*(EPI.Mixed.numbers D).x) ≤ 2*(fullRank i R D n:ℤ)

theorem filtered_lower (u : Lift.MeetsAway C G) (p : 0 < c)
    (y : RangeData D m a c w) (e : eulerBound i R D c) :
    (c:ℤ)-a-(EPI.Mixed.numbers D).x-EPI.Elliptic.loss a (EPI.Mixed.numbers D).x c w ≤
      (finrank K (slowSections i R D C a c w c) : ℤ) := by
  cases c with
  | zero => omega
  | succ n =>
    have j := Int.ofNat_le.mpr (marked_cost i R D u a (n+1) y.pos.le)
    rw [Nat.cast_add] at j
    unfold eulerBound at e
    rw [Nat.cast_succ] at e ⊢
    linarith only [e,j,total_slow_cost y]

theorem slowUpper.exact_dim (u : Lift.MeetsAway C G) (p : 0 < c)
    (y : RangeData D m a c w) (e : eulerBound i R D c) (h : slowUpper i R D C a c w) :
    (finrank K (slowSections i R D C a c w c) : ℤ) =
      (c:ℤ)-a-(EPI.Mixed.numbers D).x-EPI.Elliptic.loss a (EPI.Mixed.numbers D).x c w :=
  h.2.antisymm (filtered_lower u p y e)

end
end EPI.Incidence.Coble.TwoWeights.Branch
