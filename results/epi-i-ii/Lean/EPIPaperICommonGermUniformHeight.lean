import EPIPaperICommonGermSampleOnce

/-! A single cutoff separates all weighted subspaces of one symmetric power, over all speeds and all fields. -/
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

theorem FrameAt.detect_all [IsIntegral G.ideal.subscheme] (n : ℕ) :
    ∃ d, ∀ (L : Powers) (z : ℚ), b.Detects L z n d := by
  have := Disk.curve_proper G
  have f := finite_globals (K:=K) (M:=conormalBundle G.cartier) R.short
    (onCurve G (markedLine (separate i) D)) n
  obtain ⟨d,u⟩ := detects_rectangle (b.unfiltered n) (b.separated n)
  refine ⟨d,fun L z => ?_⟩
  intro x y e
  exact Subtype.ext (@u x.val y.val e)

end
end EPI.Incidence.Coble.TwoWeights.Branch
