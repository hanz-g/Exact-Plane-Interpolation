import EPIPaperICommonSlowProjection
import EPIPaperICommonGermOrderedWeights

/-! The quotient map takes its values in the actual line with vanishing along the crossing. Injectivity needs only the smaller vanishing. -/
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

abbrev slowLine (i : Function.Injective v) (R : G.rows) (D : Div)
    (C : Realized K (strict v fast)) (c r : ℕ) :=
  lineJets (M:=conormalBundle G.cartier) (K:=K) (j:=R.i) (π:=R.p)
    (I:=traceIdeal G C.ideal) (onCurve G (markedLine (separate i) D)) c r

def slowTop (i : Function.Injective v) (R : G.rows) (D : Div)
    (C : Realized K (strict v fast)) (a : ℤ) (c : ℕ) (w : ℝ) :=
  quotientAt (M:=conormalBundle G.cartier) (K:=K) (j:=R.i) (π:=R.p)
    (m:=c) (L:=onCurve G (markedLine (separate i) D))
    (I:=traceIdeal G C.ideal) (u₀:=slowWeights a c w) R.w

theorem top_injective (p : 0 ≤ w) (e : slowSections i R D C a (n+1) w n = ⊥) :
    Function.Injective (slowTop i R D C a (n+1) w) :=
  quotientAt_injective (M:=conormalBundle G.cartier)
    (L:=onCurve G (markedLine (separate i) D)) K R.short (slowWeights_mono a (n+1) p) e

theorem slowUpper.injective (p : 0 ≤ w) (d : 0 < c) (e : slowUpper i R D C a c w) :
    Function.Injective (slowTop i R D C a c w) := by
  cases c with
  | zero => omega
  | succ n => exact top_injective p e.1

end
end EPI.Incidence.Coble.TwoWeights.Branch
