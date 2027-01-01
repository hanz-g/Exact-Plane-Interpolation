import Mathlib.LinearAlgebra.Vandermonde
import EPIEllipticOneColumn

/-! Testing binary forms on translated diagonals. The n+1 slopes need only be distinct as germs. -/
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
open CurveEuler (HasGenus)
variable [IsIntegral G.ideal.subscheme] [SmoothOfRelativeDimension 1 (G.ideal.subscheme ↘ Spec (.of K))]
    (u : Lift.MeetsAway C G) (g : HasGenus (G.ideal.subscheme ↘ Spec (.of K)) 1)
    (q : Nonnegative D)
open TauCeti.AlgebraicGeometry (InvertibleSheaf)


abbrev vanishing (i : Function.Injective v) (R : G.rows) (D : Div)
    (C : Realized K (strict v fast)) (n r : ℕ) :=
  BinaryFrame.sections K R.i R.p (traceIdeal G C.ideal) (fun _ => r) n
      (onCurve G (markedLine (separate i) D)).obj

def FrameAt.atSlope (y : PowerSeries K) (x : fullPower i R D n) :=
  ∑ j : Fin (n+1), y ^ (j:ℕ) * b.unfiltered n x j

omit [SmoothOfRelativeDimension 1 (G.ideal.subscheme ↘ Spec (.of K))] in
theorem FrameAt.slopes {y : Fin (n+1) → PowerSeries K}
    (p : Function.Injective y) (x : fullPower i R D n)
    (h : ∀ j, b.atSlope (y j) x = 0) : x = 0 := by
  have := Disk.curve_proper G
  have : QuasiSeparatedSpace G.ideal.subscheme :=
    quasiSeparatedSpace_of_quasiSeparated (G.ideal.subscheme ↘ Spec (.of K))
  have z : Function.Injective (b.unfiltered n) :=
    germRows_injective (M:=conormalBundle G.cartier)
      (L:=onCurve G (markedLine (separate i) D)) t b.chart b.atP R.short n
  exact z ((Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero p h).trans
    (map_zero _).symm)

end
end EPI.Incidence.Coble.TwoWeights.Branch
