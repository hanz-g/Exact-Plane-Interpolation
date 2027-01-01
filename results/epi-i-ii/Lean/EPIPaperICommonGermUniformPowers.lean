import EPIPaperICommonUniformChart

/-! The same algebraic branch is available for every residual twist and every extension. -/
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
variable {C : Realized K (strict v A)} {G : Realized K (strict v B)}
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

theorem FrameAt.choose_parameter (i : Function.Injective v)
    (u : Lift.MeetsAway C G) (h : t.HasParameter) (R : G.rows) (D : Div) :
    ∃ b : FrameAt i t R D, b.Parameter := by
  have := Disk.curve_proper G
  obtain ⟨P⟩ := rational_trace u
  obtain ⟨B,v,w⟩ := uniform_chart (M:=conormalBundle G.cartier) R.short
    (onCurve G (markedLine (separate i) D)) G.ideal.subschemeι C.cartier P t h
  exact ⟨⟨B,v⟩,w⟩

def UniformPowers (i : Function.Injective v) (C : Realized K (strict v A))
    (G : Realized K (strict v B)) : Prop :=
  ∃ t : AtTrace (K:=K) (traceIdeal G C.ideal) K, t.HasParameter ∧
    ∀ (R : G.rows) (D : Div), ∃ b : FrameAt i t R D, b.Parameter

theorem uniform_powers [IsAlgClosed K] [Infinite K] [IsReduced G.ideal.subscheme]
    (i : Function.Injective v) (p : MarkedMeet.Single v A B f s P)
    (a : Actual v A f) (b : Actual v B s) (ps : Prime s)
    (u : C.ideal = FiberEquation.curve v A.1.toNat f)
    (r : G.ideal = FiberEquation.curve v B.1.toNat s)
    (w : Lift.MeetsAway C G) : UniformPowers i C G := by
  obtain ⟨t,h⟩ := uniform_branch i p a b ps u r
  exact ⟨t,h,FrameAt.choose_parameter i w h⟩

end
end EPI.Incidence.Coble.TwoWeights.Branch
