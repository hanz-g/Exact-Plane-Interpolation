import EPIEllipticBinaryCriterion
import EPIPaperICommonGermExactRectangle

/-! The remaining comparison on the elliptic curve is an identity of binary forms over a single finite local base. -/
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
def FrameAt.Vector (S : Type u) [Field S] [Algebra K S] [Algebra (LaurentSeries k) S]
    (n d : ℕ) (τ : Torus k D) : Prop :=
  ∃ a e f : PowerSeries S, EPI.Elliptic.Binary.Adapted a e f τ.trace
      (EPI.Elliptic.Binary.step n ((n:ℤ)-2*(EPI.Mixed.numbers D).x)) ∧
    ∀ x, ∃ y ∈ EPI.Elliptic.Binary.baseSpan τ S n,
      EPI.Elliptic.Binary.Truncated d a e f (overRows S (b.unfiltered n x)) y

theorem FrameAt.vector_sheet (p : EPI.Elliptic.Balanced n
    ((n:ℤ)-2*(EPI.Mixed.numbers D).x) l) (h : 0 < n) (e : b.Vector S n d τ) :
    b.Sheet S n d τ := by
  obtain ⟨a,c,f,z,y⟩ := e
  refine ⟨_,_,z.change (EPI.Elliptic.Binary.step_pos p h) n,fun x => ?_⟩
  obtain ⟨s,h₁,h₂⟩ := y x
  exact EPI.Elliptic.Binary.original τ p h h₁ h₂

end
end EPI.Incidence.Coble.TwoWeights.Branch
